// whole-program type analysis: runs all reachable code on abstract values until nothing changes
// loose: any code may do anything with it, so it keeps the general format
import { HObj, HOLE, FLAGS } from './interp.js';
import build, { TDZ as UNSET, reaching, tries, ownReads } from './build.js';
import * as V from './value.js';
import { AV, BOT, U, N, T, F, S, I, D, NAN, NZ, ARGS, O, BIG, SYM, TDZ, BOOL, NUM, NIL, ANY, OBJECT, PRIMITIVE, UNDEF, NULL, STRING, BOOLEAN, LENGTH, join, objOf, constAV, constOf, isBot, isPrivate, isSymbolName, symbolName } from './value.js';
import { PRINTS, nativeCall, generalCall, namingOfAny, SPREADS } from './natives.js';
import { COLLECTIONS, covers, instance } from './inline.js';
import { methodOfAny, fails, pairs, quiet, converts, taken } from './effects.js';
import { ERRORS } from './realm.js';
import { canMatch } from '../emit/regex.js';
import { SHARED, strings } from '../syntax/scope.js';
import { MEMBERS } from '../library/names.js';
import { known as knownAs } from '../emit/intrinsics.js';

let nextSlot = 0, nextSite = 0;
const isClass = x => x.fn.cls && (x.fn.kind === 'constructor' || x.fn.kind === 'derived');
// functions followed to names only known at runtime, past that they count as unknown ones
const RENAMED = 48;
// names the runtime can watch for, by their hash
const WATCHED = /^(?!(?:__proto__|Infinity|NaN)$)[\0-\xff]+$/;
const isAltered = (x, key) => x.altered === null || x.altered !== undefined && x.altered.has(key);
// the name what a slot holds can be called by: null for none, * for one only known at runtime
const heldAs = s => !s.cls || s === s.cls.elem ? null : s !== s.cls.extra ? s.name : s.cls.anyName || s.cls.anyText ? '*' : s.cls.endName ? '#' : null;
const EMPTY = [];
const CODE = new WeakMap(); // of functions, for every analysis of a program
const FOLLOWS = new WeakMap(); // see follows
const NONE = new Set();
const maker = f => f.single ?? f.fn;
const addReader = (slot, n) => {
  if (slot.readers === NONE) slot.readers = new Set(); else if (slot.readers.has(n)) return;
  slot.readers.add(n);
};
// where values flow through in memory
let slots = null;
export class Slot {
  constructor(name) {
    this.id = nextSlot++;
    this.name = name;
    this.av = BOT;
    this.readers = NONE;
    this.grows = 0;
    this.written = false; // at runtime
    this.loose = false; // part of something general
    this.leaked = false; // and seen by unknown code
    this.keep = false; // which cannot change it
    this.deep = this.open = false; // what is in it is general too, and what is in that
    // all are set here so objects have one shape
    this.given = this.nz = false;
    this.writers = this.env = this.binding = this.group = this.off = this.cls = this.of = this.part = this.starts = undefined;
    if (new.target === Slot) slots?.push(this);
  }
}
export class Field extends Slot {
  constructor(name, cls) {
    super(name);
    this.cls = cls;
    this.exists = false; // some instance has it
    this.absent = false; // some instance may not (yet)
    this.put = false; // came by a store, which an accessor further up would have taken
    this.e = true; // some object lists it
    this.hid = false; // others were given it hidden, or can be
    this.accessor = false;
    this.getter = this.setter = null;
    this.maybe = false; // the accessor may not be there: not yet, no more, or not in all objects
    this.coded = this.lacks = 0; // halves of an accessor, 1 the getter and 2 the setter: those in code, those a definition at runtime leaves out
    this.runtime = this.ro = this.redefined = this.fixed = this.stored = this.late = false;
    this.def = undefined;
    slots?.push(this);
  }
}

// objects made by one constructor or at one place, or one static object
export class Cls {
  constructor(id, kind, proto, name) {
    this.id = id;
    this.kind = kind; // object, array, func, native, regexp, error, date
    this.proto = proto;
    this.name = name;
    this.fields = new Map();
    this.insts = []; // static objects in it
    this.met = 0; // see gather
    this.single = null; // the only object, for singletons
    this.elem = null;
    this.at = null; // what each element can be, for small arrays never changed
    this.changed = false;
    this.least = -1; // the fewest elements a list was made with, -1 when not known
    this.most = 0;
    this.beyond = false; // stored where maybe nothing was
    this.near = false; // see place in emit/layout.js
    this.anyName = false; // not only names that end in a number
    this.endName = false; // not only numbers
    this.anyText = false;
    this.puts = null; // what overMethod found
    this.extra = null; // written under names only known at runtime
    this.fn = null;
    this.env = null;
    this.native = null;
    this.alloc = false; // allocated at runtime
    this.loose = false; // of the general form
    this.leaked = false; // and unknown code has it
    this.realm = false; // part of the language
    this.protoSlot = null; // for prototypes only known at runtime
    this.straight = null; // what was in it when it was last seen to lead to no circle
    this.owner = null; // the class or version it is only there for
    // all are set here so objects have one shape
    this.linked = this.symbols = this.listed = this.named = this.anything = this.symbolRead = this.anyKey = this.anySymbol = this.grown = this.resized = this.rewritten = this.stored = this.matched = this.printed = this.opened = this.ctor = this.retired = this.match = this.asked = this.accessors = this.whole = this.strung = this.late = this.moved = this.going = this.filled = this.refused = false;
    this.key = this.why = this.up = this.askers = this.cid = this.header = this.taken = this.size = this.keys = this.enumerated = this.digits = this.unnamed = this.deleted = undefined;
    this.fieldsOf = this.instsSeen = this.instNames = this.numbered = this.anyAccess = this.altered = this.added = this.lent = this.held = this.kept = this.over = this.within = this.takes = this.accessSeen = undefined;
    this.how = this.callers = this.callable = this.bound = this.calling = this.settles = this.source = this.flags = this.type = this.ctx = this.site = this.by = this.crowd = this.gives = this.body = this.pairsAt = this.more = this.maker = this.value = undefined;
  }
}

export class EnvD {
  constructor(id, scope, parent, env) {
    this.id = id;
    this.scope = scope;
    this.parent = parent;
    this.env = env; // null for ones made at runtime
    this.vars = new Map();
    this.into = null; // the environment this one was merged into
    this.maker = null; // the version it is made by
    this.all = [ this ]; // it and the ones merged into it
    this.slots = this.size = this.cid = this.shared = undefined;
  }
}

// callers that don't know what they pass get a version of their own, away from those that do, and so do those that leave out the last ones
const unknowns = (fn, thisv, args) => {
  if (!args || fn.usesArguments) return '';
  let r = fn.usesThis && !fn.arrow && thisv.f & O ? 'ut' : '';
  for (let n = Math.min(args.length, fn.params.length) - 1; n >= 0; n--) if (args[n].f & O) r += 'u' + n;
  let k = Math.min(args.length, fn.params.length);
  while (k > 0 && args[k - 1].f === U && !args[k - 1].o.length) k--;
  return k < fn.params.length ? `${r}n${k}` : r;
};
// what inline C hands each value to
const takers = ({ quasis }) => {
  let text = '';
  return quasis.slice(0, -1).map(q => {
    text += q.value.raw;
    let k = text.length - 1;
    for (let deep = 0; k >= 0 && (text[k] !== '(' || deep--); k--) if (text[k] === ')') deep++;
    const name = /(\w+)\s*$/.exec(text.slice(0, Math.max(k, 0)))?.[1] ?? '';
    text += 'x';
    return name;
  });
};
// functions and macros of porth
const READS_NUMBER = /^(NUM|PG_H|PG_SIZE|pw_flat|pw_flag)$/, READS_BYTES = /^(pw_cstr|pw_whole|PW_(VIEW|LENGTH|ARRAYBUFFER|DATA)|PG_DATA)$/;
export const COPIES = new Set([ 'refine', 'toprim', 'tdz' ]);
// functions that can return what their caller gave them, unknown callers learn of nothing new by that
const givesBack = fn => fn.strict && !fn.async && !fn.generator && fn.kind !== 'constructor' && fn.kind !== 'derived';
const holds = (c, i, x) => { const v = c.vals[i.id]; return v instanceof AV && v.o.includes(x); };
const NOBODY = new Set();
const numeric = x => x.op === 'const' ? typeof x.x === 'number' : x.op === 'bin' && /^([-*/%&|^]|\*\*|<<|>>>?)$/.test(x.x);
export const addsTo = i => {
  if (i.adds !== undefined) return i.adds;
  let x = i.a[2];
  if (x.op !== 'bin') return i.adds = false;
  let text = false;
  while (x.op === 'bin' && x.x === '+' || COPIES.has(x.op)) { if (x.op === 'bin') text ||= !numeric(x.a[1]); x = x.a[0]; }
  return i.adds = text && x.op === 'getelem' && x.a[0] === i.a[0] && x.a[1] === i.a[1];
};
export const added = i => {
  while (i.uses.length === 1) {
    const u = i.uses[0];
    if (u.op === 'setelem') return u.a[2] === i && addsTo(u);
    if (!COPIES.has(u.op) && !(u.op === 'bin' && u.x === '+' && u.a[0] === i)) return false;
    i = u;
  }
  return false;
};
export const tested = i => i.uses.some(u => u.op === 'refine' || u.op === 'br' || u.op === 'typeof' || (u.op === 'un' && u.x === '!') ||
  (u.op === 'bin' && u.x[1] === '=' && u.x !== '<=' && u.x !== '>='));

export const litOf = i => i.op === 'global' && !i.x.typeof && /^((Big)?(Int|Uint)\d+(Clamped)?|Float\d+)Array$/.test(i.x.name ?? i.x) ? 'global ' + (i.x.name ?? i.x) : i.op === 'const' && (i.x === null || typeof i.x !== 'object') ? `${typeof i.x} ${Object.is(i.x, -0) ? '-0' : i.x}` : null;

// what is made by a version for one callback
class Within {
  constructor(id, ctx) {
    this.id = id;
    this.ctx = ctx;
    this.site = this.by = undefined;
  }
}
export class Clone {
  constructor(id, cls, fn, ssa) {
    this.id = id;
    this.cls = cls;
    this.fn = fn;
    this.ssa = ssa;
    this.env = undefined;
    this.self = new Slot('self');
    this.newt = new Slot('new.target');
    this.rest = null; // arguments past the parameters
    this.merged = false;
    this.within = null; // see context
    this.thisv = new Slot('this');
    this.thisv.given = true;
    this.args = [];
    this.argc = null;
    this.ret = new Slot('ret');
    this.same = null; // objects given back to who gave them, see givesBack
    this.mine = this.own = BOT; // where one slot has both: these and the others
    this.passes = NOBODY; // which of this and the parameters they are
    this.thrown = new Slot('thrown');
    this.caught = null; // what its try blocks throw
    this.callers = new Set(); // instructions that can call it
    this.rooted = false; // called by something else
    this.dropped = false; // others do what it did
    this.vals = new Array(ssa.instrs.length).fill(BOT);
    this.grows = new Uint16Array(ssa.instrs.length);
    this.reach = new Uint8Array(ssa.blocks.length);
    this.edges = new Uint8Array(ssa.edges); // by the first of a block and the predecessor's index
    this.nodes = new Array(ssa.instrs.length).fill(null);
    this.suspects = null; // see checkLayouts
    this.mem = new Map(); // binding -> slot, for variables kept in memory
    // all are set here so objects have one shape
    this.sees = null; // see signedZeros
    this.nz = this.fast = this.sig = this.custom = this.generic = this.slowFunc = this.sums = this.restCls = this.appends = this.wraps = this.general = this.dense = this.checks = undefined;
    this.open = this.awake = this.all = this.sloppy = this.argcs = this.large = false;
  }
  // all it can return
  get out() { return this.same === null ? this.ret.av : join(this.ret.av, this.same.av); }
}

const LIBRARY = new Set([ 'cast', 'rawbin', 'rawlen', 'setrawlen', 'rawelem', 'anyelem', 'setrawelem', 'rawdyn', 'libget', 'libset', 'libcall', 'intrinsic', 'flag' ]);
export const isTyped = V.isTyped;
const LANGUAGE = new Set(Object.values(MEMBERS).flat().flatMap(x => x.split(' ')).concat([ 'toString', 'valueOf', 'toJSON', 'then', 'constructor', 'next', 'return', 'throw', 'get', 'set', 'message', 'name', 'stack' ]));
// it keeps what the program gave it under these, or has methods of its own that no global leads to
const KEPT = new Set([ 'value', 'reason', 'cause', 'resolve', 'reject', 'constructor', 'prototype', '__proto__', 'next', 'return', 'throw', 'then', 'get', 'set', 'toString', 'valueOf', 'toJSON', 'exec' ]);
export const known = x => !x.leaked && !x.realm && (x.kind === 'object' || x.kind === 'array' || x.kind === 'func' || x.kind === 'regexp' || x.kind === 'error');
const general = o => (o.f & O) !== 0 || o.o.some(x => !isTyped(x) && !x.realm);

// what kind of thing arrays hold, roughly
const sortOf = av => av.f & O ? '?' : av.o.length ? av.o.reduce((r, x) => { const k = x.ctor ? x.name : x.kind; return r === '' || k < r ? k : r; }, '') : av.f & S ? 'text' : av.f & NUM ? 'number' : '';
// the parameters a function calls, or a function in it can
const callsOf = ssa => {
  const out = [];
  if (ssa.instrs.length <= SMALL_CALLER) for (const i of ssa.instrs) if (i.op === 'param') {
    let x = [ i ], found = false;
    for (let k = 0; k < x.length && k < 8 && !found; k++) for (const u of x[k].uses) {
      if (u.op === 'call' && u.a[0] === x[k] || u.op === 'setvar') found = true; else if (u.op === 'refine') x.push(u);
    }
    if (found && !out.includes(+i.x)) out.push(+i.x);
  }
  return out;
};
// the parameters a function goes through by place
const listsOf = ssa => {
  const out = [];
  for (const i of ssa.instrs) if (i.op === 'param') {
    const x = [ i ];
    let found = false;
    for (let k = 0; k < x.length && k < 8 && !found; k++) for (const u of x[k].uses) {
      if ((u.op === 'getelem' || u.op === 'setelem') && u.a[0] === x[k]) found = true; else if (COPIES.has(u.op) || u.op === 'phi') { if (!x.includes(u)) x.push(u); }
    }
    if (found && !out.includes(+i.x)) out.push(+i.x);
  }
  return out;
};
const listKind = x => x.kind === 'array' ? 'A' : x.kind === 'host' && x.type in V.ELEMENTS ? x.type : '';
const SMALL_CALLER = 150, CALLBACKS = 60;
const MAX_VERSIONS = 64, CONTEXTS = 32, MANY = 24, URGENT = 34;
export class NoClone extends Error {}
// what numbers and strings ending in one can name
const NUMBERED_NAME = /(\d|NaN|Infinity)$|^(undefined|null|true|false)$/, NUMBER_NAME = /^(-?(\d+(\.\d+)?(e[+-]\d+)?|Infinity)|NaN|undefined|null|true|false)$/;

const isDigit = c => c >= 48 && c <= 57;
// what a number names as a key
export const isNumberName = k => typeof k === 'string' && (isDigit(k.charCodeAt(0)) || k[0] === '-' || k === 'NaN' || k === 'Infinity') && String(+k) === k;
const named = key => key !== null && !/^\d|^__proto__$/.test(key);
// primitives with an object for them
export const WRAPPED = S | NUM | NZ | BOOL | BIG | SYM;
export const SOME = 'some';
// what an instruction goes over
export const goesOver = i => i.op !== 'rt' ? null : i.x.name === 'getiter' ? i.a[0] : i.x.name === 'pushall' ? i.a[1] : null;
const CHECKED = new Set([ 'delete', 'bin', 'getprop', 'callm', 'getelem', 'setelem', 'setprop', 'new', 'instanceof', 'toprim', 'call', 'object', 'array' ]);
// these keep what they made, also where environments became one
const KEEPS = new Set([ 'const', 'jmp', 'closure', 'newenv' ]);
// what is given away is part of anything
const says = v => { const o = v.o.filter(x => !x.leaked), f = o.length < v.o.length ? v.f | ANY.f : v.f; return `${f} ${o.map(x => x.id).sort()} ${f & O ? '' : `${v.s} ${v.lo} ${v.hi} ${v.inst ? 1 : 0}`}`; };

export class Analysis {
  constructor(it, root, rest, split) {
    // all are set here so objects have one shape
    this.standIns = this.now = this.root_ = this.natives = this.joining = this.settling = this.uncaught = this.steps = this.frozen = this.anew = this.only = this.assume = this.hidden = this.at = this.crowd = undefined;
    slots = [];
    this.split = split; // constructors whose objects are told apart by where they are made
    this.contexts = new Map(); // how many places each has
    this.modes = new Map(); // functions with one version for all calls
    this.it = it;
    this.realm = it.realm;
    this.fixedSeen = 0; // properties found that can't be written
    this.root = root;
    this.absent = new Set(); // fields earlier rounds found to be read before they are set
    this.heldBy = new Map();
    this.names = new Map(); // written to each name of loose objects
    this.accessNames = new Set(); // of accessors defined on unknown objects, null for any
    this.stoodFor = new Set(); // see passedOver, and who looks for one
    this.sought = new Set();
    this.accessUsers = new Map(); // and what depends on there being none
    this.lengths = new Slot('lengths'); // of arrays of the runtime
    this.lengths.av = LENGTH;
    this.wildNames = new Slot('realm[?]'); // given to the language's own objects under names only known at runtime
    this.wilds = new Map(); // the same by known name, '1' for numbered ones, '' for all
    this.wildSeen = new Slot('realm[?] seen'); // what runtime modules can see of those
    this.wildOn = new Set(); // objects those can be on
    this.programSize = 0;
    this.converted = new Set(); // classes made primitives
    this.printing = new Set(); // classes console.log prints
    this.printers = new Set(); // and the calls that do
    this.cloned = 0; // instructions in all clones
    this.perFn = new Map();
    V.hooks.lost = list => { if (!this.frozen) for (const c of list) this.loosen(c); };
    V.hooks.room = (list, most) => this.room(list, most);
    this.lost = new Set(); // strings of the program that can be any string's value
    V.hooks.text = list => {
      if (this.frozen) return;
      for (const s of list) if (!this.lost.has(s)) {
        this.lost.add(s);
        for (const n of this.methodUsers.get(s) ?? EMPTY) this.push(n);
      }
    };
    this.nextId = 1;
    this.classes = [];
    this.byObj = new Map();
    this.byKey = new Map();
    this.envs = new Map();
    this.newEnvs = []; // without a layout yet
    this.clones = new Map();
    this.nextClone = 0;
    this.ssas = new Map();
    this.thrown = new Slot('thrown'); // by the runtime
    this.work = [];
    this.loosened = [];
    this.loosening = false;
    this.ownLibrary = false;
    this.loosenings = 0; // how often a class became one of the general form
    this.changes = 0; // and how often a value or slot grew
    // of the call looked at, see gaveBack
    this.back = this.fore = BOT;
    this.passed = new Set();
    this.exposed = [];
    this.slots = []; // once it is done, see release
    this.crowds = []; // objects to make one kind of
    this.grouped = 0;
    this.mergeAt = 0;
    this.above = []; // indexes in what arrays inherit from
    this.exposing = false;

    // names of properties unknown code can see, and the calls of unknown methods by name
    this.defined = new Set();
    this.texts = root.texts ??= strings(root.node);
    this.renames = false; // functions are stored under names only known at runtime
    this.anyNamed = false; // and not only those in held('*')
    this.unnamed = false; // which can be any names
    this.namers = []; // functions that say what is under a name, see namer
    this.bare = new Set(); // names functions of the language are taken not to have
    this.onNatives = new Map(); // what the program puts on one of them, by name, null: one only known at runtime
    this.methodUsers = new Map();
    for (const keys of it.touched.values()) for (const k of keys) this.defined.add(k);
    // static objects by how they were made
    this.own = new Set(it.allocated);
    this.protos = new Set();
    this.made = new Map();
    for (const o of it.allocated) {
      if (o.proto) this.protos.add(o.proto);
      if (o.kind === 'function') { const p = o.props.get('prototype')?.v; if (p instanceof HObj) this.protos.add(p); }
    }
    for (const o of it.allocated) {
      if (!o.made || this.protos.has(o)) continue;
      const l = this.made.get(o.proto);
      if (l) l.push(o); else this.made.set(o.proto, [ o ]);
    }

    this.versions = new Map(); // constant arguments functions have versions for
    this.given_ = new Map(); // and the functions given to them
    this.givens = new Map(); // what is made for those versions, by their key
    this.implicit = new Slot('implicit');
    const known = this.realm.globals.get('Symbol').props;
    this.TO_PRIMITIVE = symbolName(known.get('toPrimitive').v);
    this.HAS_INSTANCE = symbolName(known.get('hasInstance').v);
    this.ITERATOR = symbolName(known.get('iterator').v);
    this.SPREADABLE = symbolName(known.get('isConcatSpreadable').v);
    this.TAG = symbolName(known.get('toStringTag').v);
    this.SPECIES = symbolName(known.get('species').v);
    this.lastIndexes = new Set();
    this.ObjectPrototype = this.clsOf(this.realm.ObjectPrototype);
    for (const o of [ this.realm.ArrayPrototype, this.realm.ObjectPrototype ]) for (const k of o.props.keys()) if (typeof k === 'string' && isDigit(k.charCodeAt(0))) this.field(this.clsOf(o), k);
    this.global = this.clsOf(this.realm.global);
    this.watched = it.watched && this.clsOf(this.realm.global); // the global object, while the program's names are not on it
    this.main = this.newClone('main', null, root, this.ssaOf(root, rest));
    this.main.env = this.envOf(it.rootEnv);
    this.main.newt.av = UNDEF;
    this.write(this.main.thisv, root.module ? UNDEF : this.avOf(this.realm.global));
    // given to the language's own objects, by name
    this.given = new Map();
    for (const [ o, keys ] of it.touched) for (const k of keys) {
      const p = o.props.get(k), l = p ? [ p.v, p.get, p.set ].filter(x => x instanceof HObj).map(v => ({ o, v })) : [];
      if (l.length) this.given.set(k, [ ...this.given.get(k) ?? [], ...l ]);
    }
    this.asked = new Map();
    this.holding = new Set([ ...this.given.values() ].flat().map(x => x.o));
    this.elsewhere = new Set([ ...this.holding ].filter(x => x !== this.realm.global));
    for (const k of [ ...this.given.keys() ]) if (LANGUAGE.has(k) || isSymbolName(k)) this.giveOut(k);
    if (this.given.size) for (const k of strings(root.node)) if (this.given.has(k)) this.ask(k);
    this.enter(this.main);
  }

  newCls(kind, proto, name) {
    const c = new Cls(this.nextId++, kind, proto, name);
    this.classes.push(c);
    if (kind === 'array') { c.elem = new Slot(name + '[]'); c.extra = new Slot(name + '[?]'); c.elem.cls = c.extra.cls = c; }
    return c;
  }
  clsOf(o) {
    let c = this.byObj.get(o);
    if (c) return c;
    if (o.kind === 'host') {
      this.byObj.set(o, c = this.collection(o, o.type));
      c.single = o;
      c.insts.push(o);
      for (const [ k, v ] of o.data) { this.write(c.held, this.avOf(k)); this.write(c.kept, this.avOf(v)); }
      if (o.props.size) this.loosen(c);
      return c;
    }
    if (o.made && o.proto && !this.protos.has(o)) {
      c = this.apart(o.proto) ? this.madeAs(o) : this.instanceOf(o.proto);
      this.byObj.set(o, c);
      return c;
    }
    const kind = o.kind === 'function' ? o.native ? 'native' : 'func' : String(o.kind);
    c = this.newCls(kind, null, kind + (o.fn?.name ? '_' + o.fn.name : ''));
    this.byObj.set(o, c);
    c.single = o;
    c.realm = !this.own.has(o);
    c.insts.push(o);
    c.proto = o.proto ? this.clsOf(o.proto) : null;
    if (kind === 'regexp' && !canMatch(o.source, o.flags)) this.expose(c);
    if (kind === 'func') {
      c.fn = o.fn;
      c.env = this.envOf(o.env);
    } else if (kind === 'native') c.native = o.native;
      // only general arrays tell holes from undefined
      else if (kind === 'array' && o.elems.includes(HOLE) && (o.holed || o.elems.includes(undefined))) { this.expose(c); for (const x of o.elems) this.write(c.elem, x === HOLE ? UNDEF : this.avOf(x)); }
      else if (kind === 'array') { this.together(o.elems); for (const x of o.elems) this.start(c.elem, x === HOLE ? UNDEF : this.avOf(x)); }
    if (this.ownLibrary && !c.realm && kind !== 'func') this.loosen(c);
    return c;
  }
  // lists and plain objects one list holds many of, all from one place, are one kind: with a class each they'd be too many to know
  together(l) {
    if (l.length <= CONTEXTS) return;
    const by = new Map();
    for (const x of new Set(l)) {
      if (!(x instanceof HObj) || !x.site || x.made || x.under || x.unknown || x.ownSymbols || this.byObj.has(x) || this.protos.has(x) || !this.own.has(x)) continue;
      if (x.kind === 'array' ? x.props.size || x.holed || x.elems.includes(HOLE) : x.kind !== 'object' || [ ...x.props.values() ].some(p => p.get || p.set || p.ro || p.fixed || !p.e)) continue;
      const k = `${x.site._site ??= nextSite++} ${x.proto?.id} ${x.kind === 'array' ? '' : [ ...x.props.keys() ].join()}`, g = by.get(k);
      if (g) g.push(x); else by.set(k, [ x ]);
    }
    for (const g of by.values()) if (g.length > CONTEXTS) {
      const [ o ] = g, c = this.newCls(o.kind, null, o.kind);
      c.insts = g;
      if (o.kind === 'array') c.least = Math.min(...g.map(x => x.elems.length));
      for (const x of g) this.byObj.set(x, c);
      c.proto = o.proto ? this.clsOf(o.proto) : null;
      const inside = o.kind === 'array' ? [ g.flatMap(x => x.elems) ] : [ ...o.props.keys() ].map(k => g.map(x => x.props.get(k).v));
      for (const l of inside) this.together(l);
      if (o.kind === 'array') for (const x of inside[0]) this.start(c.elem, this.avOf(x));
      if (this.ownLibrary) this.loosen(c);
    }
  }
  instanceOf(proto) {
    return this.keyed('new ' + proto.id, () => {
      const p = this.clsOf(proto);
      const c = this.newCls('object', p, proto.protoOf?.fn.name || 'object');
      c.key = 'new ' + proto.id;
      c.insts = this.apart(proto) ? [] : this.made.get(proto) ?? [];
      c.ctor = true;
      return c;
    });
  }
  apart(proto) { return this.split !== null && (this.split.has(proto.protoOf) || this.split.has(proto.protoOf?.fn)) && (this.made.get(proto)?.length ?? 0) <= CONTEXTS; }
  madeAs(o) {
    return this.keyed(`new ${o.proto.id} o${o.id}`, () => {
      const c = this.newCls('object', this.clsOf(o.proto), o.proto.protoOf.fn.name || 'object');
      c.insts = [ o ];
      c.ctor = true;
      c.site = `o${o.id}`;
      return c;
    });
  }
  // what a version makes belongs to the object it is there for
  context(c = this.now?.c ?? this.at) {
    if (!c) return null;
    if (c.within !== null) return c.within;
    // what the version for unknown callers makes is mostly given away, others keep theirs
    if (c.generic && Prefs.names) return this.general ??= new Within('general', null);
    return (this.split !== null || c.custom?.site === 'general') && c.custom && c.custom.site !== undefined ? c.custom : c.cls?.ctx ?? null;
  }
  within(c) { const x = this.context(c); return x === null ? '' : ' in ' + x.id; }
  keyed(key, make) {
    let c = this.byKey.get(key);
    if (!c) { this.byKey.set(key, c = make()); c.key = key; if (this.ownLibrary) this.loosen(c); }
    return c;
  }
  siteCls(kind, node, proto, name) {
    const c = this.keyed(`${kind} ${node._site ??= nextSite++} ${name ?? ''}${this.within()}`, () => this.newCls(kind, this.clsOf(proto), `${kind}_${name ?? node.start}`));
    c.alloc = true;
    return c;
  }
  site() { return nextSite++; }
  mix(c) {
    if (c.changed || this.frozen) return;
    c.changed = true;
    if (!c.at) return;
    for (const s of c.at) for (const r of s.readers) this.push(r);
    c.at = null;
  }
  // undefined, unless arrays inherit indexes
  gapOf() {
    let r = UNDEF;
    for (const f of this.above) { const v = this.read(f); r = join(r, f.accessor ? ANY : v); }
    return r;
  }
  nth(x, k) {
    const n = x.at && constOf(k)?.v;
    if (typeof n !== 'number' || !Number.isInteger(n) || n < 0) return null;
    if (n >= x.at.length) { this.read(x.at[0]); return this.gapOf(); }
    const v = this.read(x.at[n]);
    return v.f & U ? join(v, this.gapOf()) : v;
  }
  arrayAt(node, name) { return this.siteCls('array', node, this.realm.ArrayPrototype, name); }
  errorCls(name, node = null) {
    const c = this.keyed(`error ${name} ${node === null ? '' : node._site ??= nextSite++}`, () => {
      const c = this.newCls('error', this.clsOf(this.realm[name + 'Prototype']), name);
      for (const x of [ 'message', 'stack' ]) {
        const f = new Field(x, c);
        f.exists = true;
        f.e = false;
        f.hid = x === 'message'; // one made without it gets it as any other field
        f.av = STRING;
        c.fields.set(x, f);
      }
      return c;
    });
    c.alloc = true;
    this.expose(c);
    return c;
  }

  // objects of the runtime, loose but known
  host(name, key = name, loose = true) {
    const c = this.keyed('host ' + key, () => {
      const c = this.newCls('host', this.clsOf(this.realm[name + 'Prototype']), name);
      c.type = name;
      return c;
    });
    c.alloc = true;
    if (loose) this.loosen(c);
    return c;
  }

  // a runtime object whose contents are followed
  collection(site, type) {
    const c = this.keyed(`${type} ${site._site ??= nextSite++}${this.within()}`, () => {
      const c = this.newCls('host', this.clsOf(this.realm[type + 'Prototype']), type);
      c.type = type;
      c.held = new Slot(type + ' key');
      c.kept = new Slot(type + ' value');
      return c;
    });
    c.alloc = true;
    return c;
  }

  // anything can happen to it from here on
  loosen(c) {
    if (c === this.watched) throw SHARED;
    if ((c.realm ? c.loose : c.leaked) || this.frozen) return;
    if (!this.loosening) this.crowd = this.crowded();
    c.loose = true;
    this.loosenings++;
    if (!c.realm) c.leaked = true;
    this.retire(c);
    c.why = this.loosening ? this.root_ : this.root_ = this.now;
    c.crowd = this.crowd;
    this.loosened.push(c);
    if (this.loosening) return;
    this.loosening = true;
    while (this.loosened.length) {
      const c = this.loosened.pop();
      if (c.kind === 'func' && c.fn.constructs) this.field(c, 'prototype');
      if (!c.realm) for (const o of c.insts) for (const k of o.props.keys()) this.field(c, k);
      if (!c.realm) for (const f of c.fields.values()) if (f.exists) this.defines(f.name);
      if (!c.realm) for (const f of c.fields.values()) this.looseSlot(f, c.fn?.cls && f.name === 'prototype');
      if (c.elem) { this.mix(c); this.looseSlot(c.elem); this.looseSlot(c.extra); }
      if (c.value) this.looseSlot(c.value, true);
      if (c.anyAccess) for (const s of [ c.anyAccess.getter, c.anyAccess.setter ]) this.looseSlot(s, true);
      if (c.kept) this.looseSlot(c.kept, true);
      // unknown code can settle its promise with anything
      if (c.settles) this.write(c.settles.value, ANY);
      if (c.gives) this.looseSlot(c.gives, true);
      if (c.bound) for (const s of [ c.bound.f, c.bound.self, ...c.bound.args ]) this.looseSlot(s, true);
      if (c.kind === 'host' && c.held) this.looseSlot(c.held, true);
      if (c.enumerated) for (const n of c.enumerated) this.push(n);
      if (c.askers) for (const n of c.askers) this.push(n);
      if (c.numbered) for (const n of c.numbered) this.push(n);
      if (c.realm) continue;
      if (c.proto) this.loosen(c.proto);
      if (c.protoSlot) this.looseSlot(c.protoSlot, true);
      if (c.kind === 'func') this.enterGeneric(c);
    }
    this.loosening = false;
  }
  crowded() {
    if (!this.now) return false;
    const { c, i } = this.now, l = i.a.map(x => c.vals[x.id]).filter(v => v instanceof AV);
    return l.every(v => !(v.f & O) && v.o.every(x => !x.leaked || x.realm || x.crowd)) && l.some(v => v.o.length > 1);
  }
  // unknown code reading from it can run a getter with it as this
  fromUnknown(c, seen = null) {
    for (; c; c = c.proto) if (c.protoSlot) {
      if (seen?.has(c)) return false;
      (seen ??= new Set()).add(c);
      return (c.protoSlot.av.f & O) !== 0 || c.protoSlot.av.o.some(x => this.fromUnknown(x, seen));
    }
    return false;
  }
  // general from here on, what is in it can keep a layout
  expose(c) {
    if (c === this.watched) throw SHARED;
    if (c.loose || this.frozen) return;
    // always are, whatever is in them
    if (c.kind === 'host' && !c.leaked && (c.held || c.gives || c.bound)) return;
    if (!known(c) || this.fromUnknown(c)) return this.loosen(c);
    c.loose = true;
    this.loosenings++;
    this.retire(c);
    this.exposed.push(c);
    if (this.exposing) return;
    this.exposing = true;
    while (this.exposed.length) {
      const c = this.exposed.pop();
      if (c.leaked) continue;
      if (c.kind === 'func' && c.fn.constructs) this.field(c, 'prototype');
      for (const o of c.insts) for (const k of o.props.keys()) this.field(c, k);
      for (const f of c.fields.values()) { this.exposeSlot(f, f.name === 'prototype' && c.kind === 'func'); for (const s of [ f.getter, f.setter ]) if (s) this.exposeSlot(s, true); }
      for (const s of [ c.elem, c.extra ]) if (s) this.exposeSlot(s);
      if (c.protoSlot) this.exposeSlot(c.protoSlot, true);
      for (const n of [ ...c.enumerated ?? [], ...c.askers ?? [], ...c.numbered ?? [] ]) this.push(n);
      if (c.proto && !c.proto.realm) this.expose(c.proto);
      const of = c.maker ?? (c.single?.protoOf ? this.clsOf(c.single.protoOf) : null);
      if (of) this.expose(of);
      if (c.kind === 'func') {
        const g = this.cloneFor(c, ANY, 0, null, true);
        for (const s of [ ...g.args, g.rest, g.thisv, g.newt, g.ret, g.same ]) if (s) this.exposeSlot(s);
      }
    }
    this.exposing = false;
  }
  // builtins written out only do objects with a layout
  retire(c) {
    if (!c.lent) return;
    for (const [ n, f ] of c.lent) {
      if (f.fn.goesOver && !c.leaked) continue;
      n.general = true;
      this.push(n);
      f.callers.delete(n);
      if (!f.callers.size) f.retired = true;
      c.lent.delete(n);
    }
  }
  exposeSlot(s, deep = false) {
    if (deep && !s.deep) { s.deep = true; for (const o of s.av.o) this.expose(o); }
    if (s.loose) return;
    s.loose = s.keep = true;
    for (const r of s.readers) this.push(r);
  }
  open(c) {
    if (c.realm || c.leaked || c.opened) return;
    c.opened = true;
    this.expose(c);
    if (!known(c)) return;
    for (const f of c.fields.values()) for (const s of [ f, f.getter, f.setter ]) if (s) this.openSlot(s);
    for (const s of [ c.elem, c.extra ]) if (s) this.openSlot(s);
  }
  openSlot(s) {
    if (s.open) return;
    s.open = true;
    for (const o of s.av.o) this.open(o);
  }
  // keep: others see what is in it but can't change it
  // finding the value can make the slot general before it is in it
  start(s, v) {
    s.av = join(s.av, v);
    if (s.leaked) this.escape(v, heldAs(s));
  }
  looseSlot(s, keep = false) {
    if (s.leaked && (keep || !s.keep)) return;
    s.loose = s.leaked = true;
    this.escape(s.av, heldAs(s));
    if (s.accessor) this.hold(s.name, OBJECT);
    if (s.getter) this.looseSlot(s.getter, true);
    if (s.setter) this.looseSlot(s.setter, true);
    // what a class's prototype has: only who names it replaces it
    if (Prefs.names && !keep && s.cls?.single?.protoOf && !s.accessor && !isAltered(s.cls, s.name) && WATCHED.test(s.name) && !isBot(s.av) && !(s.av.f & O)) { s.method = s.keep = true; for (const r of s.readers) this.push(r); return; }
    s.keep = keep;
    if (!keep) s.av = ANY;
    for (const r of s.readers) this.push(r);
  }
  // code we follow changes what a class's prototype has under a name, null: one only known at runtime
  alters(x, key) {
    if (!Prefs.names || x.realm || !x.single?.protoOf || isAltered(x, key)) return;
    if (key === null) x.altered = null; else (x.altered ??= new Set()).add(key);
    for (const f of key === null ? x.fields.values() : [ this.field(x, key) ]) {
      if (f.method) { f.method = false; this.looseSlot(f); }
      for (const r of f.readers) this.push(r);
    }
  }
  // the functions unknown objects hold under a name, OBJECT with them when one can be any. under *: a name only known at runtime
  held(name) {
    let s = this.heldBy.get(name);
    if (!s) this.heldBy.set(name, s = new Slot('held ' + name));
    return s;
  }
  hold(name, av) {
    if (name === null || this.frozen) return;
    const own = av.o.filter(x => x.kind === 'func'), other = av.f & O || av.o.some(x => x.kind === 'native' || x.kind === 'host');
    // copied under the names they have, or see renamed
    const wild = name === '*' || name === '#', had = this.held(name).av.o;
    if (wild && had.length + own.length > RENAMED && own.some(x => !had.includes(x))) return this.renamesAny();
    if (own.length || other && !wild) this.write(this.held(name), V.withFlags(other && !wild ? OBJECT : BOT, -1, own));
  }
  heldAny(key) { const h = join(this.read(this.held(key)), this.read(this.held('*'))); return NUMBERED_NAME.test(key) ? join(h, this.read(this.held('#'))) : h; }
  // unknown functions can be under any name from here on
  anyNames() {
    if (this.unnamed || this.frozen) return;
    this.unnamed = true;
    for (const l of this.methodUsers.values()) for (const n of l) this.push(n);
  }
  // f says what other objects have under the name it gets as parameter key: a proxy's get, or a reviver, whose parameter value is there already
  namer(f, key, value = -1) {
    if (this.frozen) return;
    if (f.f & O || f.o.some(x => x.kind !== 'func' ? x.kind === 'native' || x.kind === 'host' : x.bound)) this.anyNames();
    for (const x of f.o) if (x.kind === 'func' && !this.namers.some(n => n.x === x && n.key === key && n.value === value)) this.namers.push({ x, key, value });
    this.checkNamers();
  }
  checkNamers() {
    for (const { x, key, value } of this.namers) {
      if (x.fn.async || x.fn.generator) continue;
      const c = this.cloneFor(x, ANY, 0, null, true);
      this.awake(c);
      for (const i of c.ssa.instrs) if (i.op === 'ret' && c.reach[i.b.id]) {
        const v = this.renamedBy(c, i.a[0], key, value, new Set());
        this.hold('*', v);
        if (v.f & O || v.o.some(x => x.kind === 'native' || x.kind === 'host')) this.anyNames();
      }
    }
  }
  // what a value has that was not read under the name a parameter gives
  renamedBy(c, i, key, value, seen) {
    const v = c.vals[i.id];
    if (seen.has(i) || !(v instanceof AV) || !(v.f & O) && !v.o.some(x => x.kind === 'func' || x.kind === 'native' || x.kind === 'host')) return BOT;
    seen.add(i);
    const asked = i => { while (i && (i.op === 'refine' || i.op === 'tdz')) i = i.a[0]; return i?.op === 'param' && +i.x === key; };
    let from = null;
    switch (i.op) {
      case 'param': if (+i.x === value) return BOT; break;
      case 'refine': case 'tdz': return this.renamedBy(c, i.a[0], key, value, seen);
      case 'phi': return i.a.reduce((r, x) => join(r, this.renamedBy(c, x, key, value, seen)), BOT);
      case 'getelem': if (asked(i.a[1])) from = c.vals[i.a[0].id]; break;
      case 'callm': if (i.x.key === 'get' && asked(i.a[2]) && c.vals[i.a[0].id]?.o.length === 1 && c.vals[i.a[0].id].o[0].single === this.realm.globals.get('Reflect')) from = c.vals[i.a[1].id];
    }
    if (!(from instanceof AV) || from.o.some(x => x.kind === 'array' || x.extra && !isBot(x.extra.av))) return v;
    for (const x of from.o) if (!x.leaked && !x.realm) for (const f of x.fields.values()) this.hold(f.name, f.av);
    return BOT;
  }
  // a method of an unknown object: one of those held under its name, which are told what they get
  callNamed(key, args, recv, f = BOT) {
    const h = this.heldAny(key);
    const any = !Prefs.names || this.unnamed || h.f & O || KEPT.has(key) || this.isNative(key) || this.anyNamed && this.lost.has(key) || this.mayAccess(key);
    if (this.now && !this.frozen) this.node(this.now.c, this.now.i).named = !any;
    if (any) return this.callUnknown([ ...recv.o.length ? [ recv ] : [], f, ...args ]);
    this.escape(recv); // its own method may only be met later
    for (const x of f.o) if (x.kind !== 'func') this.escape(objOf(x));
    this.unknown();
    return join(ANY, this.callKnown(join(h, V.withFlags(f, 0, f.o.filter(x => x.kind === 'func'))).o, recv, args));
  }
  // what a method of an unknown object has to be when objects only we know are passed to it, null for anything
  expected(c, i, args) {
    const n = i.op === 'callm' ? (c.general ?? c).nodes[i.id] : null;
    if (!n?.named || !args.some(x => x.o.some(y => !y.leaked && !y.realm))) return null;
    return [ ...new Set([ ...this.heldAny(i.x.key).o, ...n.also ?? EMPTY ]) ].filter(x => !isTyped(x) && !isClass(x));
  }
  isNative(key) { this.onlyLanguage(key, /./); return this.realm.methodNames.has(key) || (this.natives?.has(key) ?? true); }
  // unknown code can call what gives names, which it does with the names it has when they are found through their owner
  givesNames(o) {
    const { globals } = this.realm, of = o.single;
    if (of === globals.get('JSON') || of === globals.get('Proxy') || /^(Object\.(definePropert(y|ies)|create|fromEntries|prototype\.__defineGetter__)|Reflect\.(defineProperty|set)|JSON\.parse|Proxy\.revocable)$/.test(o.native)) this.anyNames();
      else if (o === this.global || of === globals.get('Object') || of === globals.get('Reflect')) this.renamed(ANY, ANY);
  }
  // the same, read from what can be the global object, a prototype or a constructor of the language
  readsGiver(key) {
    if (key === 'JSON' || key === 'Proxy') this.anyNames();
      else if (key === '__defineGetter__' || key === '__defineSetter__') this.accessOn(null);
      else if (/^define(Property|Properties)$|^fromEntries$/.test(key)) this.renamed(ANY, ANY);
  }
  escape(av, name = null) {
    this.hold(name, av);
    if (av.s) V.hooks.text(av.s);
    for (const o of av.o) {
      if (o.realm && o.single && this.given?.size) this.giveOut(null, o.single);
      if (o.realm && !o.leaked && !this.frozen) {
        o.leaked = true;
        this.loosenings++;
        this.givesNames(o);
        if (o === this.global) for (const f of o.fields.values()) if (f.runtime) { this.escape(f.av, f.name); for (const s of [ f.getter, f.setter ]) if (s) { this.escape(s.av); this.hold(f.name, OBJECT); } }
        if (o.askers) for (const n of o.askers) this.push(n);
        this.seeWild();
      }
      this.loosen(o);
    }
  }
  // null when unknown
  holders(v) {
    if (v.f & O) return null;
    const out = new Set(), up = c => this.upward(c, p => { if (p.single) out.add(p.single); });
    let all = true;
    for (const x of v.o) all = up(x) && all;
    for (const [ f, p ] of [ [ S, 'String' ], [ NUM, 'Number' ], [ BOOL, 'Boolean' ] ]) if (v.f & f) up(this.clsOf(this.realm[p + 'Prototype']));
    return all ? out : null;
  }
  moved(x) {
    if (x.moved) return;
    x.moved = true;
    for (const f of x.fields.values()) for (const n of f.readers) this.push(n);
    for (const n of x.askers ?? []) this.push(n);
  }
  // one class can be many objects, so it can't inherit from itself
  loops(x, list, seen = new Set()) {
    for (const y of list) {
      if (y === x) return true;
      if (seen.has(y)) continue;
      seen.add(y);
      if (this.loops(x, y.protoSlot ? y.protoSlot.av.o : y.proto ? [ y.proto ] : EMPTY, seen)) return true;
    }
    return false;
  }
  reparent(o, p, fresh = false) {
    if (o.f || !o.o.every(known) || p.f & (O | U) || !p.o.every(x => known(x) || x.realm)) return false;
    const to = V.withFlags(p, N);
    if (o.o.some(x => this.loops(x, to.o))) return false;
    if (!isBot(to)) for (const x of o.o) {
      if (x.lends) this.accessFrom(to);
      if (!x.protoSlot) {
        x.protoSlot = new Slot('prototype of ' + x.name);
        if (!fresh || p.f & ~N) x.protoSlot.av = x.proto ? objOf(x.proto) : NULL;
        for (const f of x.fields.values()) for (const n of f.readers) this.push(n);
        for (const n of x.askers ?? []) this.push(n);
      }
      this.write(x.protoSlot, to);
      this.expose(x);
      for (const y of to.o) if (!y.realm) this.expose(y);
    }
    return true;
  }
  // false when it can be more than that
  copyAll(to, from) {
    if (to.f || !to.o.every(x => x.kind === 'object' && known(x))) return false;
    if (from.o.some(x => !known(x))) from = join(OBJECT, V.withFlags(from, from.f, from.o.filter(known)));
    for (const x of [ ...to.o, ...from.o ]) this.expose(x);
    if (from.f & O) { this.unknown(); for (const x of to.o) this.setAny(x, ANY, STRING); }
    if (from.f & S) for (const x of to.o) this.setAny(x, STRING, STRING);
    for (const y of from.o) {
      if (this.now) (y.enumerated ??= new Set()).add(this.now);
      this.ownFields(y);
      for (const f of [ ...y.fields.values() ]) if (f.exists && f.e !== false && !isPrivate(f.name)) {
        let v = this.read(f);
        if (f.accessor) { const g = this.read(f.getter); this.unknown(); v = join(v, isBot(g) ? UNDEF : this.callBack(g, objOf(y, y.single), [])); }
        for (const x of to.o) this.writeField(this.field(x, f.name), v);
      }
      const v = join(join(y.extra ? this.read(y.extra) : BOT, this.gotAny(y)), y.kind === 'array' ? this.read(y.elem) : BOT);
      if (!isBot(v)) for (const x of to.o) this.setAny(x, v, STRING);
    }
    return true;
  }
  givenAs(key, from) {
    let r = BOT;
    for (const { o, v } of this.given.get(key) ?? []) if (!from || from.has(o)) if (o.props.get(key)?.v === v) r = join(r, this.avOf(v)); else this.giveOut(key);
    return r;
  }
  // the program has the name as a string
  ask(key, from = null) {
    for (const { o } of this.given.get(key) ?? []) if (!from || from.has(o)) this.write(this.askedOf(o), this.givenAs(key, new Set([ o ])));
  }
  askedOf(o) {
    let s = this.asked.get(o);
    if (!s) this.asked.set(o, s = new Slot('asked'));
    return s;
  }
  askedFrom(c, from) {
    let r = BOT;
    for (const o of from ?? this.holding) if (this.holding.has(o) && (from || o !== this.realm.global)) r = join(r, this.read(this.askedOf(o)));
    if (c.ssa.ops.has('forinkeys')) for (const [ k, l ] of [ ...this.given ]) if (l.some(x => x.o.props.get(k)?.e)) r = join(r, this.givenAs(k, from));
    return r;
  }
  unasked() {
    return this.hidden ??= [ ...new Set([ ...this.given.values() ].flat().map(x => this.clsOf(x.v))) ].filter(isTyped);
  }
  // key: null for any, from: the object it comes from, but: one it does not
  giveOut(key = null, from = null, but = null) {
    if (this.frozen) return;
    for (const k of key === null ? [ ...this.given.keys() ] : this.given.has(key) ? [ key ] : []) {
      const l = this.given.get(k), rest = l.filter(x => from ? x.o !== from : x.o === but);
      if (rest.length === l.length) continue;
      if (rest.length) this.given.set(k, rest); else this.given.delete(k);
      for (const x of l) if (!rest.includes(x)) this.escape(this.avOf(x.v), k);
    }
  }
  genericClone(cls) { return this.clones.get(cls.id + 'g') ?? null; }
  // guesses for methods of objects nobody follows: the class of a node, what it extends, whether a method gives back this
  classOfNode(node) {
    if (!this.nodeClasses) {
      this.nodeClasses = new Map();
      for (const c of this.classes) if (c.kind === 'func' && c.fn.cls && c.fn.constructs) this.nodeClasses.set(c.fn.cls, this.nodeClasses.has(c.fn.cls) ? null : c);
    }
    return this.nodeClasses.get(node) ?? null;
  }
  parentOf(c) {
    const of = (c.protoSlot ? c.protoSlot.av.o : c.proto ? [ c.proto ] : EMPTY).filter(x => x.kind === 'func' && x.fn.cls);
    return of.length === 1 ? of[0] : null;
  }
  accessorsNamed(kind, key) {
    if (!this.namedAccessors) {
      this.namedAccessors = new Map();
      for (const c of this.classes) if (c.kind === 'func' && (c.fn.kind === 'get' || c.fn.kind === 'set') && !c.fn.isStatic) {
        const name = c.fn.name.replace(/#m[0-9a-z]+$/, ''), l = this.namedAccessors.get(name);
        if (l) l.push(c); else this.namedAccessors.set(name, [ c ]);
      }
    }
    return this.namedAccessors.get(`${kind} ${key}`) ?? EMPTY;
  }
  givesThis(f) {
    const known = (this.thisGivers ??= new Map());
    if (!known.has(f)) {
      const ends = this.genericClone(f)?.ssa?.instrs.filter(i => i.op === 'ret') ?? EMPTY, root = v => { while (v?.op === 'refine' || v?.op === 'tdz') v = v.a[0]; return v; };
      known.set(f, ends.length > 0 && ends.every(i => root(i.a[0])?.op === 'this'));
    }
    return known.get(f);
  }
  enterGeneric(cls) {
    const c = this.cloneFor(cls, ANY, 0, null, true);
    c.open = true;
    this.awake(c);
    this.write(c.thisv, cls.fn.kind === 'constructor' ? OBJECT : ANY);
    this.write(c.newt, ANY);
    for (const s of c.args) this.write(s, ANY);
    if (c.rest) this.write(c.rest, ANY);
    this.looseSlot(c.ret, true);
    if (cls.fn.generator && !cls.fn.async) this.loosen(this.generated(c));
    this.looseSlot(c.thrown, true);
  }
  nameSlot(key) {
    let s = this.names.get(key);
    if (!s) this.names.set(key, s = new Slot('.' + key));
    return s;
  }

  writeName(key, v) {
    this.defines(key);
    this.hold(key, v);
    this.write(this.nameSlot(key), v);
    this.write(this.nameSlot('*'), v);
  }

  avOf(v) { return v instanceof HObj ? objOf(this.clsOf(v), v) : constAV(v); }

  field(c, key) {
    let f = c.fields.get(key);
    if (f) return f;
    if (c === this.watched && this.it.watched.has(key)) throw SHARED;
    f = new Field(key, c);
    c.fields.set(key, f);
    if (c.realm && (key === 'undefined' || key === 'NaN' || key === 'Infinity') && c.single === this.realm.global) f.ro = true;
    if (isSymbolName(key)) {
      c.symbols = true;
      if (c.symbolRead) this.expose(c);
    }
    // reading these throws for some
    if (c.kind === 'func' && (key === 'caller' || key === 'arguments')) this.loosen(c);
    if (c.kind === 'func' && key === 'prototype' && c.fn?.generator) this.loosen(c);
    if (c.kind === 'regexp' && key === 'lastIndex') f.e = false; // its own, but not listed
    if (isNumberName(key)) (c.digits ??= []).push(f);
    let has = 0, listed = 0;
    for (const o of c.insts) {
      const p = o.props.get(key);
      if (!p) continue;
      has++;
      if (p.e) listed++;
      if (p.get || p.set) {
        this.accessor(f);
        f.coded |= (p.get ? 1 : 0) | (p.set ? 2 : 0);
        if (p.get) f.getter.av = join(f.getter.av, this.avOf(p.get));
        if (p.set) f.setter.av = join(f.setter.av, this.avOf(p.set));
        for (const x of [ f.getter, f.setter ]) if (x.leaked || c.realm) this.escape(x.av); else if (x.loose) for (const o of x.av.o) this.expose(o);
        continue;
      }
      this.start(f, this.avOf(p.v));
      if (p.ro) f.ro = true;
      if (p.fixed) f.fixed = true;
    }
    if (has) {
      if (c.realm) { f.exists = true; this.indexed(f); if (key === this.ITERATOR && c.kind !== 'native') this.walks(c); } else this.there(f);
      f.e = listed > 0;
      if (listed && listed < has) f.absent = true; // from some lists
    }
    if (this.wild(c, key)) { f.absent = true; f.av = join(f.av, c.extra.av); }
    if (has < c.insts.length || this.absent.has(c.key + '.' + key)) f.absent = true;
    if (c.kind === 'func' && key === 'prototype' && !c.single && c.fn.constructs) {
      this.there(f);
      f.e = false;
      f.av = objOf(this.protoOf(c));
    }
    if (f.exists && (key === this.TO_PRIMITIVE || key === this.HAS_INSTANCE || key === this.TAG || key === this.ITERATOR)) for (const r of this.implicit.readers) this.push(r);
    if (!c.realm) if (c.leaked) this.looseSlot(f, c.fn?.cls && key === 'prototype'); else if (c.loose) { this.exposeSlot(f, key === 'prototype' && c.kind === 'func'); if (c.opened) this.openSlot(f); }
    return f;
  }
  ownFields(c) {
    if (c.fieldsOf === c.insts.length) return;
    c.fieldsOf = c.insts.length;
    for (const o of c.insts) for (const k of o.props.keys()) this.field(c, k);
  }
  // what is not in an array is looked for in these
  indexed(f) {
    if (!f.cls.realm || typeof f.name !== 'string' || !isDigit(f.name.charCodeAt(0)) || f.cls.single !== this.realm.ArrayPrototype && f.cls.single !== this.realm.ObjectPrototype || this.above.includes(f)) return;
    this.above.push(f);
    for (const x of new Set(this.clones.values())) for (const i of x.ssa.instrs) if (i.op === 'getelem' || i.op === 'callm') this.push(this.node(x, i));
  }
  there(f) {
    f.exists = true;
    if (f.name === this.ITERATOR) this.walks(f.cls);
    // a name only known at runtime can have been this one
    if (!f.cls.realm && this.wild(f.cls, f.name)) { f.absent = true; f.av = join(f.av, f.cls.extra.av); }
    this.indexed(f);
    this.maybeGone(f);
    if (f.cls.realm ? this.now : f.cls.leaked) this.defines(f.name);
  }
  // an iterator on or below one of these: the runtime has to ask for it
  walks(c) {
    if (this.ownIterators) return;
    this.upward(c, p => { if (p.realm && [ 'ArrayPrototype', 'MapPrototype', 'SetPrototype' ].some(x => this.realm[x] === p.single)) this.ownIterators = true; });
  }
  gone(c, key) {
    (c.deleted ??= new Set()).add(key);
    const f = this.field(c, key);
    if (f.exists) { this.maybeGone(f); this.write(f, UNDEF); } else for (const n of f.readers) this.push(n);
  }
  // a runtime name can be any of them
  removes(c, key) {
    if (!c.realm) return;
    if (key !== null) return this.gone(c, key);
    for (const k of c.single?.props.keys() ?? []) if (!c.deleted?.has(k)) this.gone(c, k);
  }
  maybeGone(f) {
    const { deleted } = f.cls;
    if (!deleted || f.absent && f.maybe || !deleted.has(null) && !deleted.has(f.name)) return;
    f.absent = f.maybe = true;
    for (const r of f.readers) this.push(r);
  }
  defines(name) {
    if (this.defined.has(name)) return;
    this.defined.add(name);
    for (const n of this.methodUsers.get(name) ?? []) this.push(n);
  }
  // named after one of the language's symbols
  customizes(v, symbol) {
    const names = [ symbolName(this.realm.globals.get('Symbol').props.get(symbol).v), 'exec', 'flags' ];
    if (this.now) for (const x of names) { const l = this.methodUsers.get(x); if (l) l.add(this.now); else this.methodUsers.set(x, new Set([ this.now ])); }
    const says = p => names.some(x => {
      const f = this.field(p, x), av = this.read(f), given = p.realm && p.single.props.get(x);
      if (given && given.v?.native !== 'RegExp.prototype.exec') return true;
      return f.exists && !(p.realm && av.o.length === 1 && !av.f && av.o[0].native === 'RegExp.prototype.exec');
    });
    if (says(this.clsOf(this.realm.RegExpPrototype))) return true;
    for (const x of v.o) if (known(x)) for (let p = x; p && !p.realm; p = p.proto) if (p.protoSlot || (x.kind === 'regexp' ? says(p) : this.has(p, names[0]))) return true;
    return ((v.f & O) !== 0 || v.o.some(x => !known(x))) && this.defined.has(names[0]);
  }
  renamed(k, v) {
    if (!(k.f & (S | O | SYM)) || k.f === S && k.s) return;
    this.hold('*', v);
    const other = v.f & O || v.o.some(x => x.kind === 'native' || x.kind === 'host');
    if (!(k.f & (S | O)) || this.anyNamed || this.renames && !other || !other && !v.o.some(x => x.kind === 'func')) return;
    if (other) this.renamesAny(); else this.renames = this.asksNames();
  }
  // calls by a name the program has as text are asked again
  asksNames() {
    for (const [ name, l ] of this.methodUsers) if (this.texts.has(name)) for (const n of l) this.push(n);
    return true;
  }
  renamesAny() { if (!this.anyNamed) this.renames = this.anyNamed = this.asksNames(); }
  onlyLanguage(name, on) {
    const l = this.methodUsers.get(name);
    if (this.now) if (l) l.add(this.now); else this.methodUsers.set(name, new Set([ this.now ]));
    if (this.defined.has(name) || this.renames && this.texts.has(name)) return false;
    if (!this.natives) {
      this.natives = new Map();
      const seen = new Set(), visit = (o, depth) => {
        if (!(o instanceof HObj) || seen.has(o)) return;
        seen.add(o);
        for (const [ k, p ] of o.props) {
          const n = p.v instanceof HObj && p.v.native;
          if (n) { const l = this.natives.get(k); if (l) l.push(n); else this.natives.set(k, [ n ]); }
          if (depth < 3) visit(p.v, depth + 1);
        }
      };
      for (const v of this.realm.globals.values()) visit(v, 0);
    }
    return this.natives.get(name)?.every(n => on.test(n)) ?? false;
  }
  accessor(f) {
    if (f.accessor) return;
    f.accessor = true;
    if (f.leaked) this.hold(f.name, OBJECT);
    if (f.cls.lends) this.accessOn(f.name);
    for (const n of f.readers) this.push(n);
    // the general implementation calls accessors for names only known at runtime
    for (const n of f.cls.askers ?? EMPTY) this.push(n);
    f.cls.accessors = true;
    if (!f.cls.realm) if (isPrivate(f.name) || f.cls.kind === 'array') this.loosen(f.cls); else if (f.cls.anyKey) this.keyedAccessors(f.cls);
    f.getter = new Slot('get ' + f.name);
    f.setter = new Slot('set ' + f.name);
    if (f.loose) for (const x of [ f.getter, f.setter ]) { x.loose = x.keep = x.deep = true; x.leaked = f.leaked; }
    for (const r of f.readers) this.push(r);
  }
  has(c, key) {
    if (this.now) addReader(this.implicit, this.now);
    const list = this.protosOf(c), f = this.field(c, key);
    this.read(f);
    if (c.leaked && key === this.HAS_INSTANCE && this.customizes(OBJECT, 'hasInstance')) return true;
    return f.exists || c.anything && (key === this.ITERATOR || key === this.HAS_INSTANCE || key === this.TO_PRIMITIVE) || c.extra !== null && !isBot(c.extra.av) && c.anySymbol === true || list !== null && list.some(p => !p.realm && this.has(p, key));
  }
  spreads(v) { return v.o.some(x => { const r = this.lookup(x, this.SPREADABLE); return (r.f & ~U) !== 0 || r.o.length > 0; }); }
  decides(f) {
    let any = false;
    for (const x of f.o) if (this.has(x, this.HAS_INSTANCE)) { any = true; if (isTyped(x)) this.loosen(x); }
    return any;
  }
  // used with an unknown key, or gone through
  anyKey(x) {
    this.upward(x, p => {
      if (p.realm || p.anyKey) return;
      p.anyKey = true;
      if (p.accessors) this.keyedAccessors(p);
    });
  }
  // the runtime finds these by name and calls them
  keyedAccessors(x) {
    this.expose(x);
    for (const n of x.enumerated ?? []) this.push(n);
  }
  // [ class, accessor ] for all a key can name, null when there can be others
  accessorsOf(x) {
    const out = [];
    let lost = false;
    const all = this.upward(x, p => {
      if (!p.realm) {
        this.asking(p);
        if (p.accessSeen !== p.insts.length) {
          p.accessSeen = p.insts.length;
          for (const o of p.insts) for (const [ k, q ] of o.props) if (q.get || q.set) this.field(p, k);
        }
        if (p !== x && !known(p) && !(Prefs.names && p.single?.protoOf && !p.moved) && (p.anyAccess || this.mayAccess(null))) lost = true;
      }
      if (p.anyAccess) out.push([ p, p.anyAccess ]);
      if (p.accessors) for (const f of p.fields.values()) if (f.accessor && !isPrivate(f.name)) out.push([ p, f ]);
    });
    return all && !lost ? out : null;
  }
  protoOf(x) {
    if (x.loose && !x.fields.has('prototype') && !x.single) this.field(x, 'prototype');
    return this.keyed('proto of ' + x.id, () => {
      const p = this.newCls('object', this.ObjectPrototype, x.fn.name + '.prototype');
      p.maker = p.owner = x;
      p.alloc = p.late = true;
      const f = new Field('constructor', p);
      f.exists = true;
      f.e = false;
      f.av = objOf(x);
      p.fields.set('constructor', f);
      return p;
    });
  }
  // goes through x and all that can be above it, false when that can be anything
  upward(x, visit, seen = null) {
    for (let p = x; p; p = p.proto) {
      if (p.protoSlot && seen?.has(p)) return true;
      visit(p);
      if (!p.protoSlot) continue;
      (seen ??= new Set()).add(p);
      const list = this.protosOf(p);
      if (list === null) return false;
      let all = true;
      for (const q of list) all = this.upward(q, visit, seen) && all;
      return all;
    }
    return true;
  }
  // null when that can be anything
  protosOf(c) {
    if (!c.protoSlot) return c.proto ? [ c.proto ] : EMPTY;
    const v = this.read(c.protoSlot);
    if (v.f & O) return null;
    // what a constructor makes can become its prototype
    if (c.straight !== v) {
      if (this.loops(c, v.o)) { this.loosen(c); return null; }
      c.straight = v;
    }
    return v.o;
  }

  envOf(env) {
    // scopes nothing is captured from have none at runtime
    while (env?.parent && !env.scope.env.length) env = env.parent;
    if (!env) return null;
    let e = this.envs.get(env);
    if (!e) {
      this.envs.set(env, e = new EnvD(this.nextId++, env.scope, this.envOf(env.parent), env));
      this.newEnvs.push(e);
    }
    return e;
  }
  rootEnv(e) {
    if (!(e instanceof EnvD)) return null;
    while (e?.into) e = e.into;
    return e;
  }
  unify(x, y) {
    x = this.rootEnv(x); y = this.rootEnv(y);
    if (x === y || !x || !y) return x;
    if (x.scope !== y.scope) throw new Error('environments of different scopes');
    if (y.env && !x.env) [ x, y ] = [ y, x ];
    y.into = x;
    x.shared = true;
    x.all.push(...y.all);
    for (const [ b, t ] of x.vars) if (!y.vars.has(b)) for (const e of y.all) this.write(t, this.initial(e, b));
    for (const [ b, s ] of y.vars) {
      const t = this.varSlot(x, b);
      for (const r of s.readers) { addReader(t, r); this.push(r); }
      if (s.writers) { t.writers ??= new Set(); for (const w of s.writers) t.writers.add(w); }
      t.written ||= s.written;
      this.write(t, s.av);
    }
    x.parent = this.unify(x.parent, y.parent) ?? x.parent;
    return x;
  }
  varSlot(e, b) {
    if (!(e instanceof EnvD)) e = null;
    while (e && e.scope !== b.scope) e = e.parent;
    e = this.rootEnv(e);
    if (!e) throw new Error('no environment for ' + b.name);
    let s = e.vars.get(b);
    if (!s) {
      e.vars.set(b, s = new Slot(b.name));
      s.env = e;
      s.binding = b;
      for (const x of e.all) this.start(s, this.initial(x, b));
    }
    return s;
  }
  initial(e, b) {
    if (!e.env) return b.kind === 'var' && this.absent.has('var ' + b.id) ? UNDEF : BOT;
    const c = e.env.cells.get(b);
    return !c.tdz ? this.avOf(c.value) : b.early ? V.UNSET : BOT;
  }

  ssaOf(fn, body) {
    let s = this.ssas.get(fn);
    if (!s) {
      s = CODE.get(fn);
      if (!s) CODE.set(fn, s = build(fn, body, this.root.scope));
      this.ssas.set(fn, s);
      this.programSize += s.instrs.length;
      // those of a rest parameter aren't parameters of their own
      fn.argsObject ??= s.ops.has('arguments') && s.instrs.some(i => i.op === 'arguments' && i.uses.some(u => fn.rest !== null || !(u.op === 'getprop' && u.x === 'length' || u.op === 'getelem' && u.a[1] !== i ||
        (u.op === 'callm' && u.x.key === 'apply' || u.op === 'callspread' && u.x.on) && u.a[2] === i && u.a[0] !== i && u.a[1] !== i)));
    }
    return s;
  }
  newClone(key, cls, fn, ssa) {
    const c = new Clone(this.nextClone++, cls, fn, ssa);
    this.clones.set(key, c);
    return c;
  }
  literals(cls, lits) {
    const { fn } = cls;
    if (!lits || !lits.some((x, n) => x && n < fn.params.length)) return '';
    fn.loops ??= this.ssaOf(fn).blocks.some(b => b.preds.some(p => p.id >= b.id));
    if (!fn.loops || fn.usesArguments) return '';
    const key = 'l' + lits.slice(0, fn.params.length).map(x => x ?? '').join();
    let seen = this.versions.get(cls);
    if (!seen) this.versions.set(cls, seen = new Set());
    if (!seen.has(key)) {
      if (seen.size >= 4 || this.frozen) return '';
      seen.add(key);
    }
    return key;
  }
  // every access asks which kind of list it has, unless that is one
  lists(fn, args) {
    if (!args || !args.length || !fn.params.length || fn.usesArguments) return '';
    const ssa = this.ssaOf(fn);
    let r = '';
    for (const n of ssa.lists ??= listsOf(ssa)) {
      const v = args[n];
      if (v === undefined || v.f & ~NIL || !v.o.length) continue;
      const kind = listKind(v.o[0]);
      if (kind && v.o.every(x => listKind(x) === kind)) r += `k${n}${kind}`;
    }
    return r;
  }
  // small functions get a version for each function they are given to call
  callbacks(cls, args) {
    const { fn } = cls;
    if (!args || !args.length || !fn.params.length || fn.usesArguments || cls.how !== undefined) return '';
    const ssa = this.ssaOf(fn), takes = ssa.calls ??= callsOf(ssa);
    if (!takes.length) return '';
    let key = `f${cls.id}`;
    for (const n of takes) {
      const v = args[n];
      if (v !== undefined && v.f === 0 && v.o.length === 1 && v.o[0].kind === 'func' && v.o[0].alloc) key += `c${n}:${v.o[0].id}`;
    }
    if (key === `f${cls.id}`) return '';
    let seen = this.given_.get(fn);
    if (!seen) this.given_.set(fn, seen = new Map([ [ '', 0 ] ])); // with how many there are
    let own = seen.get(key);
    if (own === undefined) {
      if (this.frozen) return '';
      // unknown code can call them with anything. the first call decides, later ones and the emitter get the same
      own = +(seen.get('') < CALLBACKS && !cls.leaked && takes.some(n => { const v = args[n]; return v !== undefined && v.f === 0 && v.o.length === 1 && !v.o[0].leaked; }));
      seen.set(key, own);
      seen.set('', seen.get('') + own);
    }
    return own ? key : '';
  }
  // at: the node calling, while emitting
  cloneFor(cls, thisv, argc, lits, generic = false, args = null, at = null) {
    const c = this.versionFor(cls, thisv, argc, lits, generic, args, at);
    if (this.frozen) return c;
    if (this.now) {
      c.callers.add(this.now);
      this.write(this.thrownBy(this.now), this.read(c.thrown));
    } else c.rooted = true;
    return c;
  }
  versionFor(cls, thisv, argc, lits, generic, args, at) {
    const fn = cls.fn, mode = generic ? null : this.modes.get(fn);
    if (mode === 'general') {
      const g = this.clones.get(cls.id + 'g');
      if (g && (g.open || this.frozen)) return g;
      if (this.frozen) throw new NoClone('no general version of ' + cls.name);
      this.enterGeneric(cls);
      return this.clones.get(cls.id + 'g');
    }
    if (mode === 'shared') {
      const per = this.perFn.get(fn);
      if (per?.shared) return this.frozen ? per.shared : this.join(per.shared, cls, argc);
    }
    const counted = fn.usesArguments && !fn.argsObject;
    let key = String(cls.id), custom = null;
    if (generic) {
      key += 'g';
    } else {
      if ((fn.usesThis || fn.kind === 'derived') && !fn.arrow && thisv.o.length === 1 && thisv.f === 0) { custom = thisv.o[0]; key += 't' + custom.id; }
      if (counted) key += 'a' + argc;
    }
    const given = generic ? '' : this.callbacks(cls, args);
    let lit = generic ? '' : this.literals(cls, lits) + given;
    if (!generic) {
      // the emitter may know more of a value than was passed here
      const same = key + lit, apart = (this.frozen ? at?.apart?.get(same) : null) ?? unknowns(fn, thisv, args) + this.lists(fn, args);
      if (!this.frozen && this.now) (this.now.apart ??= new Map()).set(same, apart);
      lit += apart;
    }
    key += lit;
    let c = this.clones.get(key);
    const shared = c || generic ? null : this.perFn.get(fn)?.shared;
    if (shared) return this.frozen ? shared : this.join(shared, cls, argc);
    if (!c && this.frozen) {
      // narrower than anything seen, the general version takes it
      const general = String(cls.id) + (counted ? 'a' + argc : '');
      c = this.clones.get(general + lit) ?? this.clones.get(general);
      if (!c) throw new NoClone('no clone for ' + key);
    }
    if (!c) {
      const ssa = this.ssaOf(fn);
      let per = this.perFn.get(fn);
      if (!per) this.perFn.set(fn, per = { list: [], shared: null });
      if (counted && fn.argsObject) return this.cloneFor(cls, thisv, argc, lits, generic);
      if (mode === 'shared') {
        per.shared = this.make(`s${fn.id}`, cls, ssa, null, argc, false);
        return this.join(per.shared, cls, argc);
      }
      // past this much code or this many versions, one takes the rest
      if (per.list.length && (per.list.length >= MAX_VERSIONS || this.cloned + ssa.instrs.length > this.programSize * 3 + 200000)) {
        if (!generic) {
          per.shared = this.make(`s${fn.id}`, cls, ssa, null, argc, false);
          return this.join(per.shared, cls, argc);
        }
        const g = per.generic;
        if (g) { this.join(g, cls, 0); this.clones.set(key, g); return g; }
      }
      c = this.make(key, cls, ssa, custom, argc, generic, given !== '');
      per.list.push(c);
      if (generic) per.generic ??= c;
    }
    return c;
  }
  argsObject(fn) {
    fn.argsObject = true;
    for (const c of this.perFn.get(fn)?.list ?? []) for (const s of [ c.ret, c.same ]) for (const r of s?.readers ?? EMPTY) this.push(r);
  }
  make(key, cls, ssa, custom, argc, generic, given = false) {
    const { fn } = cls, c = this.newClone(key, cls, fn, ssa);
    if (given) {
      let w = this.givens.get(key);
      if (!w) this.givens.set(key, w = new Within(`g${this.givens.size}`, this.split !== null && custom && custom.site !== undefined ? custom : cls.ctx ?? null));
      c.within = w;
    }
    this.cloned += ssa.instrs.length;
    c.env = cls.env;
    c.custom = custom;
    c.generic = generic;
    c.self.av = objOf(cls, cls.single);
    const counted = fn.usesArguments && !fn.argsObject && !generic;
    if (counted) c.argc = argc;
    const n = Math.max(fn.params.length, fn.node.params.length, counted ? argc : 0);
    for (let i = 0; i < n; i++) { const s = new Slot('arg' + i); s.given = true; c.args.push(s); }
    if (fn.rest !== null) c.rest = c.args[+fn.rest];
    // how many a general version gets isn't known, others can go by number
    if (fn.usesArguments && (fn.argsObject || generic)) {
      c.all = true;
      for (const s of c.args) this.looseSlot(s, true);
    }
    if (!fn.strict && fn.usesThis && !fn.arrow) { c.sloppy = true; c.wraps = fn.wholeThis; }
    if (fn.generator) this.looseSlot(c.ret, true);
    if (fn.async) this.promised();
    if (fn.generator || fn.async) this.looseSlot(c.thrown, true);
    if (!generic || fn.generator || fn.async) this.awake(c);
    return c;
  }
  // what is thrown can reach a promise, and from there anything
  promised() {
    if (this.thrown.leaked || this.frozen) return;
    this.looseSlot(this.thrown, true);
    this.looseSlot(this.main.thrown, true);
    this.unknown();
  }
  thrownBy({ c, i }) {
    const mark = c.ssa.ops.has('trypush') && tries(c.ssa).get(i).at(-1);
    return mark ? this.caughtBy(c, mark) : c.thrown;
  }
  caughtBy(c, mark) {
    c.caught ??= new Map();
    let s = c.caught.get(mark);
    if (!s) c.caught.set(mark, s = new Slot('caught'));
    return s;
  }
  awake(c) {
    if (c.awake) return;
    c.awake = true;
    this.enter(c);
  }
  join(c, cls, argc) {
    c.merged = true;
    if (cls.env !== c.env) c.env = this.unify(c.env, cls.env);
    this.write(c.self, objOf(cls, cls.single));
    if (c.argc !== null && c.argc !== argc) {
      while (c.args.length < argc) c.args.push(new Slot('arg' + c.args.length));
      const known = c.argcs;
      c.argcs = true;
      for (let i = Math.min(c.argc, argc); i < c.args.length; i++) this.write(c.args[i], UNDEF);
      if (!known || c.argc < argc) {
        c.argc = Math.max(c.argc, argc);
        for (const i of c.ssa.instrs) if (i.a.some(x => c.vals[x.id] instanceof AV && c.vals[x.id].f & ARGS)) this.push(this.node(c, i));
      }
    }
    return c;
  }
  enter(c) {
    c.reach[0] = 1;
    this.pushBlock(c, 0);
  }

  // last: the slot it read last
  node(c, i) { return c.nodes[i.id] ??= { c, i, queued: false, general: false, last: null }; }
  // the node a call was analyzed at, once done: it knows which versions were chosen there
  noted(c, i) { return this.frozen && i ? (c.general ?? c).nodes[i.id] : null; }
  push(n) {
    // the others are done and must not see what is assumed here
    if (this.only && n.c !== this.only) return;
    if (n.queued) return;
    n.queued = true;
    this.work.push(n);
  }
  pushBlock(c, id) {
    const b = c.ssa.blocks[id];
    for (let i = b.ins.length - 1; i >= 0; i--) this.push(this.node(c, b.ins[i]));
    for (let i = b.phis.length - 1; i >= 0; i--) this.push(this.node(c, b.phis[i]));
  }
  edge(c, from, to) {
    let fresh = false;
    const e = c.edges, { preds, first } = to;
    if (preds.length < 32) { for (let j = 0; j < preds.length; j++) if (preds[j] === from && !e[first + j]) { e[first + j] = 1; fresh = true; } }
    else {
      let at = from.places?.get(to);
      if (at === undefined) {
        at = [];
        for (let j = 0; j < preds.length; j++) if (preds[j] === from) at.push(j);
        (from.places ??= new Map()).set(to, at);
      }
      for (const j of at) if (!e[first + j]) { e[first + j] = 1; fresh = true; }
    }
    if (!fresh) return;
    if (!c.reach[to.id]) {
      c.reach[to.id] = 1;
      this.pushBlock(c, to.id);
    } else for (const p of to.phis) this.push(this.node(c, p));
  }

  read(slot) {
    const { now } = this;
    if (now && now.last !== slot && !this.frozen) {
      addReader(slot, now);
      now.last = slot;
    }
    return slot.av;
  }
  write(slot, av, first = false) {
    if (this.frozen) return;
    if (slot.of && !first) this.mix(slot.of);
    if (slot.loose) {
      if (slot.leaked) this.escape(av, heldAs(slot)); else if (slot.open) for (const o of av.o) this.open(o); else if (slot.deep) for (const o of av.o) this.expose(o);
      if (!slot.keep) return;
    }
    if (this.now) {
      slot.written = true;
      (slot.writers ??= new Set()).add(this.now);
    }
    let n = join(slot.av, av);
    if (n === slot.av || this.anew && says(slot.av) === says(n)) return;
    this.changes++;
    if (n.o.length > MANY) this.gather(n.o);
    if (++slot.grows > 4) n = V.widen(slot.av, n);
    // each object can come and go once
    if (slot.grows > 2000 + 4 * this.classes.length) throw new Error('slot keeps growing ' + slot.name);
    slot.av = n;
    for (const r of slot.readers) this.push(r);
  }
  writeField(f, av, defined = false, store = !defined) {
    if (this.frozen) return;
    if (store && this.now && f.exists && !f.e && (f.hid || f.absent)) this.shows(f); // an object without it gets it as any other
    if (this.now) f.runtime = true;
    if (f.accessor && !f.maybe) { f.maybe = true; for (const r of f.readers) this.push(r); } // the value takes its place
    if (!f.exists) {
      this.there(f);
      if (f.cls.enumerated) for (const n of f.cls.enumerated) this.push(n);
      if (isNumberName(f.name)) for (const n of f.cls.numbered ?? []) this.push(n);
      if (f.cls.single || !defined && (f.cls.kind !== 'object' || f.cls.late)) f.absent = true;
      for (const r of f.readers) this.push(r);
    }
    this.write(f, av);
    if (f.cls.added) this.write(f.cls.added, f.av);
  }

  run() {
    let steps = this.mergeAt = 0;
    while (this.work.length || this.crowds.length) {
      if (this.crowds.length && (steps >= this.mergeAt || !this.work.length)) { this.now = null; this.mergeSites(); this.mergeAt = steps + (this.cloned >> 2); continue; }
      const n = this.work.pop();
      n.queued = false;
      const { c, i } = n;
      if (!c.reach[i.b.id] || c.dropped || c.cls?.retired) continue;
      steps++;
      // done after this
      if (i.op === 'const' || i.op === 'jmp') c.nodes[i.id] = null;
      this.now = n;
      c.suspects = null;
      const old = c.vals[i.id];
      const call = i.op === 'callm' || i.op === 'call';
      if (call) { this.back = this.fore = BOT; this.passed.clear(); }
      let av = i.op === 'const' ? this.constant(i) : this.eval(c, i);
      if (call && this.passed.size && !this.frozen) this.gaveBack(c);
      if (av === undefined || av === null) continue;
      if (this.assume && av instanceof AV) av = this.assume(c, i, av);
      if (!(av instanceof AV)) {
        if (old !== av && !(this.anew && old instanceof EnvD && this.rootEnv(old) === this.rootEnv(av))) { this.changes++; c.vals[i.id] = av; for (const u of i.uses) this.push(this.node(c, u)); }
        continue;
      }
      av = join(old, av);
      if (av === old || this.anew && says(old) === says(av)) continue;
      this.changes++;
      if (av.o.length > MANY) this.gather(av.o);
      if (++c.grows[i.id] > 3 && i.op === 'phi' || c.grows[i.id] > 40) av = V.widen(old, av);
      c.vals[i.id] = av;
      for (const u of i.uses) this.push(this.node(c, u));
    }
    this.now = null;
    this.steps = (this.steps ?? 0) + steps;
  }

  shows(f) {
    if (f.e) return;
    f.e = true;
    for (const l of [ f.readers, f.cls.enumerated, f.cls.askers ]) for (const n of l ?? EMPTY) this.push(n);
  }
  addAbsent(keys) {
    for (const c of this.classes) if (c.key) for (const f of c.fields.values()) if (!f.absent && keys.has(c.key + '.' + f.name)) {
      f.absent = true;
      for (const l of [ f.readers, c.enumerated ?? EMPTY ]) for (const n of l) this.push(n);
    }
    for (const e of this.envs.values()) for (const [ b, slot ] of e.vars) if (keys.has('var ' + b.id)) this.write(slot, UNDEF);
  }

  // everything once more: whether something changed that those it matters to weren't told of
  again() {
    const had = this.changes + this.loosenings;
    this.anew = true;
    for (const c of new Set(this.clones.values())) if (!c.dropped && !c.cls?.retired) for (const b of c.ssa.blocks) if (c.reach[b.id])
      for (const l of [ b.ins, b.phis ]) for (let k = l.length - 1; k >= 0; k--) if (!KEEPS.has(l[k].op)) this.push(this.node(c, l[k]));
    this.run();
    this.anew = false;
    return this.changes + this.loosenings !== had;
  }
  settleAll() {
    if (this.ownLibrary) return this.run();
    for (;;) {
      this.run();
      const n = this.loosenings;
      this.checkLayouts();
      this.checkNamers();
      this.checkGiven();
      if (!this.work.length && n === this.loosenings) return;
    }
  }
  // values can mix typed objects with others, each operation has to handle both
  checkLayouts() {
    // once for each name of a class
    const asked = new Map(), reach = (x, key) => {
      if (!isTyped(x)) return;
      let l = asked.get(x);
      if (!l) asked.set(x, l = new Set());
      if (!l.has(key)) { l.add(key); this.reachable(x, key); }
    };
    for (const c of this.classes) if (isTyped(c) && c.accessors) for (const f of c.fields.values())
      if (f.accessor && (!isBot(f.av) || [ f.getter, f.setter ].some(s => !isBot(s.av) && !(V.isStatic(s.av) && s.av.o[0]?.kind === 'func')))) { this.expose(c); break; }
    for (const c of this.classes) if (isTyped(c) && c.protoSlot) {
      const p = c.protoSlot.av;
      if (p.f || p.o.length !== 1) this.expose(c); else c.proto = p.o[0];
    }
    // what is below a prototype of the general form that can be many objects
    for (const c of this.classes) if (isTyped(c) && c.proto && !c.proto.realm && !c.proto.single && !isTyped(c.proto)) this.expose(c);
    for (const c of new Set(this.clones.values())) {
      for (const i of c.suspects ??= (c.ssa.checked ??= c.ssa.instrs.filter(i => CHECKED.has(i.op) || i.op === 'rt' && (i.x.name === 'superget' || goesOver(i)))).filter(i => {
        if (!c.reach[i.b.id]) return false;
        const v = i.a.length ? c.vals[(goesOver(i) ?? i.a[0]).id] : null;
        return c.nodes[i.id]?.makes || i.op === 'bin' && (i.x === '==' || i.x === '!=') || v instanceof AV && v.o.some(isTyped);
      })) {
        const over = goesOver(i), v = i.a.length ? c.vals[(over ?? i.a[0]).id] : null, n = c.nodes[i.id];
        if (n?.makes && !n.general && n.makes.some(x => x.loose && !x.realm)) { n.general = true; this.push(n); }
        if (i.op === 'bin') {
          if (i.x !== '==' && i.x !== '!=') continue;
          const w = c.vals[i.a[1].id];
          this.now = this.node(c, i);
          for (const [ x, y ] of [ [ v, w ], [ w, v ] ]) if (x.f & (NUM | BOOL | S | BIG | SYM)) for (const o of y.o) if (known(o)) this.loosen(o);
          continue;
        }
        if (!(v instanceof AV) || !v.o.some(isTyped)) continue;
        this.now = this.node(c, i);
        switch (i.op) {
          case 'getprop': for (const x of v.o) reach(x, i.x); break;
          case 'callm': for (const x of v.o) reach(x, i.x.key); break;
          case 'rt': {
            if (over) { for (const x of v.o) if (x.kind !== 'array') reach(x, this.ITERATOR); break; }
            const k = constOf(c.vals[i.a[2].id]);
            for (const x of v.o) if (isTyped(x) && x.proto) {
              if (!x.proto.single && !this.link(x, x.proto)) this.expose(x);
              if (k) reach(x.proto, String(k.v));
            }
            break;
          }
          case 'getelem': {
            const k = c.vals[i.a[1].id];
            for (const x of v.o) {
              if (!isTyped(x) || x.kind === 'array') continue;
              if (this.keyStrings(V.without(k, NUM | NZ)) === null) {
                let p = x;
                while (p && isTyped(p)) p = p.proto;
                if (!this.named(x) || p && !p.single) this.expose(x);
                continue;
              }
              for (const s of this.indexes(x, k) ?? []) reach(x, s);
              for (const s of this.keyStrings(V.without(k, NUM | NZ)) ?? []) reach(x, s);
            }
            break;
          }
          case 'setelem': {
            const k = c.vals[i.a[1].id];
            for (const x of v.o) if (isTyped(x) && x.kind !== 'array' && this.keyStrings(k) === null && !this.named(x)) this.expose(x);
            break;
          }
          case 'setprop': for (const x of v.o) if (isTyped(x) && x.kind === 'func' && i.x === 'length') this.expose(x); break;
          case 'delete': {
            const k = c.vals[i.a[1].id], key = k.sym ? symbolName(k.sym) : constOf(k) ? String(constOf(k).v) : null;
            for (const x of v.o) if (isTyped(x) && (this.field(x, key).accessor || this.wild(x, key))) this.expose(x);
            break;
          }
          case 'new': for (const x of v.o) if (isTyped(x) && x.fn?.constructs && !isTyped(this.constructed(x, c, i))) this.expose(x); break;
          case 'instanceof': {
            const f = c.vals[i.a[1].id];
            for (const x of v.o) if (isTyped(x)) {
              const r = this.isInstance(x, f);
              if (r === null && this.decides(f)) this.loosen(x);
                else if (r === null || r === SOME && !f.o.every(y => this.link(x, this.read(this.field(y, 'prototype')).o[0]))) this.expose(x);
            }
            break;
          }
          case 'toprim': for (const x of v.o) if (isTyped(x)) {
            for (const m of [ 'toString', 'valueOf' ]) { const f = this.lookup(x, m); if (!V.isStatic(f) || f.f || this.toPrim(c, i, x, i.x).f & O) this.loosen(x); }
            break;
          }
        }
      }
    }
    for (const x of this.converted) if (isTyped(x)) for (const m of [ 'toString', 'valueOf' ]) { const f = this.lookup(x, m); if (!V.isStatic(f) || f.f) this.loosen(x); }
    for (const c of this.classes) if (c.kind === 'array' && !c.realm && !c.leaked && c.insts.some(x => x.props.size)) if (c.insts.some(x => x.props.has('constructor'))) this.loosen(c); else if (isTyped(c)) this.expose(c);
    // the language's method is there until it has its own
    for (const c of this.classes) if (isTyped(c) && c.proto && c.kind !== 'array') for (const f of c.fields.values())
      if (f.exists && f.absent && !f.accessor) { const d = this.find(c, c.proto, f.name); if (!V.isStatic(d) || !c.late && d.o.some(x => x.realm)) { this.expose(c); break; } }
    const { ArrayPrototype, ObjectPrototype } = this.realm;
    if ([ ArrayPrototype, ObjectPrototype ].some(o => this.clsOf(o).anyName || [ ...o.props.keys() ].some(k => /^\d+$/.test(k)) || this.clsOf(o).digits?.some(f => f.exists)) || this.lookup(this.clsOf(ArrayPrototype), 'join').o.some(x => x.native !== 'Array.prototype.join'))
      for (const c of this.classes) if (c.kind === 'array' && !c.realm) this.loosen(c);
    for (const c of this.classes) if (isTyped(c) && c.listed && (c.extra && !isBot(c.extra.av) || this.absent.has(c.key + '.' + ORDER) || [ ...c.fields.values() ].some(f => f.exists && f.absent && f.e !== false && !isPrivate(f.name) && !isSymbolName(f.name)))) this.expose(c);
    this.now = null;
  }
  // finds the prototype at runtime, false when it can't
  link(x, to) {
    for (let p = x; p !== to; p = p.proto) if (!p.proto.single && !p.ctor && !p.late) return false;
    for (let p = x; p !== to; p = p.proto) if (!p.proto.single) p.linked = true;
    return true;
  }
  reachable(x, key) {
    if (!isTyped(x) || key === 'length' && x.kind === 'array') return;
    const av = this.lookup(x, key);
    if (V.isStatic(av)) return;
    for (let p = x, first = true; p; p = p.proto, first = false) {
      const f = this.field(p, key);
      if (!f.exists) continue;
      if (f.accessor) { if (!p.single || p.realm) this.expose(x); return; }
      if (!first && !p.single && !this.link(x, p)) return this.expose(x);
      if (!f.absent) return;
      // what is above it, for objects that do not have it yet
      if (p.proto && !V.isStatic(this.find(x, p.proto, key))) this.expose(x);
      return;
    }
  }

  constant(i) { return i.x === HOLE ? UNDEF : i.x === UNSET ? V.UNSET : constAV(i.x); }
  eval(c, i) {
    const val = n => c.vals[i.a[n].id];
    if (c.fn.library) {
      if (LIBRARY.has(i.op)) return i.t ? knownAs(i.t) : this.libraryOp(c, i);
      if (i.t && (i.op === 'param' || i.op === 'this' || i.op === 'phi' || i.op === 'refine' || i.op === 'toprim')) return knownAs(i.t);
    }
    switch (i.op) {
      case 'phi': {
        let r = BOT;
        const e = c.edges, { first } = i.b;
        for (let n = 0; n < i.a.length; n++) if (e[first + n]) {
          const v = val(n);
          if (!(v instanceof AV)) return v;
          r = join(r, v);
        }
        return r;
      }
      case 'jmp': this.edge(c, i.b, i.b.succs[0]); return;
      case 'br': {
        const v = val(0);
        if (V.mayTrue(v)) this.edge(c, i.b, i.b.succs[0]);
        if (V.mayFalse(v)) this.edge(c, i.b, i.b.succs[1]);
        return;
      }
      case 'trypush':
        // calls can always run out of stack
        this.throws('RangeError');
        this.throws('TypeError');
        for (const s of i.b.succs) this.edge(c, i.b, s);
        return;
      case 'trypop': return;
      case 'ret': {
        const v = val(0);
        if (!v.o.length || !givesBack(c.fn)) { this.write(c.ret, v); return; }
        const back = v.o.filter(x => this.isGiven(c, i.a[0], x, new Set())), other = v.o.filter(x => !back.includes(x)), from = new Set(c.passes);
        if (back.length) this.rootsOf(c, i.a[0], from, new Set());
        let more = from.size > c.passes.size;
        if (more) c.passes = from;
        if (c.generic) {
          if (back.length) {
            if (c.same === null) { c.same = new Slot('same'); more = true; if (c.cls.loose) this.exposeSlot(c.same); }
            this.write(c.same, V.withFlags(v, 0, back));
          }
          this.write(c.ret, V.withFlags(v, -1, other));
        } else {
          const p = join(c.mine, V.withFlags(v, 0, back)), q = join(c.own, V.withFlags(v, 0, other));
          if (p !== c.mine || q !== c.own) { c.mine = p; c.own = q; more = true; }
          this.write(c.ret, v);
        }
        if (more) for (const s of [ c.ret, c.same ]) for (const r of s?.readers ?? EMPTY) this.push(r);
        return;
      }
      case 'throw':
        // printed when nobody catches it
        for (const x of val(0).o) if (isTyped(x)) {
          (this.uncaught ??= new Set()).add(x);
          x.strung = true;
          this.toPrim(c, i, x, 'string');
        }
        this.write(this.thrownBy({ c, i }), val(0));
        return;
      case 'catch': return join(this.read(this.thrown), this.read(this.caughtBy(c, i.x)));

      case 'param': {
        if (i.x >= c.args.length) return UNDEF;
        return this.read(c.args[+i.x]);
      }
      case 'this': return this.read(c.thisv);
      case 'self': return this.read(c.self);
      case 'newtarget': return this.read(c.newt);
      case 'arguments': return c.argc === null ? OBJECT : V.ARGUMENTS;
      case 'tdz': {
        const v = val(0);
        if (v.f & TDZ && i.x !== null) this.throws('ReferenceError');
        return V.without(v, TDZ);
      }
      case 'env': return c.env;
      case 'newenv': {
        const p = this.rootEnv(val(0)), key = `${i.x.id} ${p?.id} ${c.id}`;
        const own = c.general?.vals[i.id] ?? c.vals[i.id];
        if (own instanceof EnvD) {
          if (!this.frozen && own.parent && p && this.rootEnv(own.parent) !== p) this.unify(own.parent, p);
          return this.rootEnv(own);
        }
        let e = this.envs.get(key);
        if (!e) {
          this.envs.set(key, e = new EnvD(this.nextId++, i.x, p, null));
          this.newEnvs.push(e);
        }
        e.maker ??= c;
        return e;
      }
      case 'copyenv': return val(0);
      case 'getvar': return val(0) === BOT ? BOT : this.read(this.varSlot(val(0), i.x));
      case 'setvar': if (val(0) !== BOT) this.write(this.varSlot(val(0), i.x), val(1)); return;
      case 'getmem': {
        const s = this.memSlot(c, i.x);
        this.read(s);
        // the fast version starts from what is known of the other one
        if (this.assume) return (c.general ?? c).vals[i.id];
        c.ssa.sees ??= reaching(c.ssa);
        return c.ssa.sees.get(i).reduce((r, w) => join(r, w ? c.reach[w.b.id] ? c.vals[w.a[0].id] : BOT : s.starts), BOT);
      }
      case 'setmem':
        this.write(this.memSlot(c, i.x), val(0));
        c.ssa.sees ??= reaching(c.ssa);
        i.seen ??= c.ssa.instrs.filter(x => x.op === 'getmem' && c.ssa.sees.get(x).includes(i));
        for (const x of i.seen) this.push(this.node(c, x));
        return;
      case 'closure': {
        const e = val(0);
        if (e === BOT) return BOT;
        // environments that became one leave closures under the names of others
        if (c.general) return c.general.vals[i.id];
        const env = this.rootEnv(e);
        return objOf(this.keyed(`fn ${i.x.id} ${env?.id}`, () => {
          const f = this.newCls('func', this.clsOf(this.realm.FunctionPrototype), 'func_' + i.x.name);
          f.fn = i.x;
          f.env = e instanceof EnvD ? e : null;
          f.ctx = this.context(c);
          f.alloc = true;
          return f;
        }));
      }
      case 'global': {
        const name = i.x.name ?? i.x;
        if (name === 'Promise' || name === '__Porffor_setFatalHook') this.promised();
        const g = this.realm.globals, gc = this.clsOf(this.realm.global);
        const f = this.field(gc, name), v = this.read(f);
        if (f.accessor) {
          const by = gc.leaked || !f.runtime ? BOT : this.read(f.getter);
          this.unknown();
          return isBot(by) ? ANY : join(v, this.callBack(by, objOf(gc, gc.single), []));
        }
        if (g.has(name)) return join(this.avOf(g.get(name)), f.exists ? v : BOT);
        const named = this.read(this.nameSlot(name));
        if (f.exists && !gc.leaked && isBot(named)) { this.asking(gc); this.throws('ReferenceError'); return i.x.typeof ? join(v, UNDEF) : v; }
        if (this.realm.lacks(name)) return ANY;
        if (f.exists || gc.loose || !isBot(named)) {
          this.throws('ReferenceError');
          return isBot(named) ? join(v, UNDEF) : join(join(v, named), ANY);
        }
        if (i.x.typeof) return UNDEF;
        this.throws('ReferenceError');
        return BOT;
      }

      case 'un': {
        const v = val(0);
        if (isBot(v)) return BOT;
        if (i.x === '!') {
          const t = V.mayTrue(v), f = V.mayFalse(v);
          return t && f ? BOOLEAN : t ? V.FALSE : V.TRUE;
        }
        const n = V.toNumber(v);
        if (i.x === '+') return i.steps && v.f & BIG && this.root.bigints ? join(n, V.BIGINT) : n;
        const big = v.f & BIG ? V.BIGINT : BOT;
        if (big !== BOT) return isBot(n) ? big : join(big, V.NUMBER);
        if (i.x === '~') return V.arith('^', n, constAV(-1));
        const k = constOf(n);
        if (k) return constAV(-k.v);
        if (!(n.f & (I | D))) return n;
        return new AV(n.f | (n.lo <= 0 && n.hi >= 0 ? NZ : 0), -n.hi, -n.lo);
      }
      case 'typeof': {
        const v = val(0), out = [];
        if (v.f & U) out.push('undefined');
        if (v.f & (N | ARGS)) out.push('object');
        if (v.f & BOOL) out.push('boolean');
        if (v.f & NUM) out.push('number');
        if (v.f & S) out.push('string');
        if (v.f & BIG) out.push('bigint');
        if (v.f & SYM) out.push('symbol');
        if (v.f & O) out.push('object', 'function');
        for (const o of v.o) out.push(o.kind === 'func' || o.kind === 'native' || o.callable ? 'function' : 'object');
        return out.length ? V.strings(out) : BOT;
      }
      case 'toprim': {
        const v = val(0);
        if (v.f & O) this.unknown();
        if (v.o.length === 0) return v.f & O ? PRIMITIVE : v;
        let r = v.f & O ? PRIMITIVE : V.withFlags(v, -1, []);
        if (this.assume && v.f) return r;
        for (const o of v.o) r = join(r, this.toPrim(c, i, o, i.x));
        return r;
      }
      case 'bin': return i.steps && val(0).f & BIG ? join(V.BIGINT, this.binary(i.x, V.without(val(0), BIG), val(1))) : this.binary(i.x, val(0), val(1));
      case 'instanceof': {
        const v = val(0), f = val(1);
        if (isBot(v) || isBot(f)) return BOT;
        if (this.decides(f)) { this.escape(f); this.escape(v); this.unknown(); return BOOLEAN; }
        if (f.f || f.o.some(x => x.kind !== 'func' && x.kind !== 'native' || x.kind === 'func' && (this.read(this.field(x, 'prototype')).f & ~O || this.field(x, 'prototype').absent || isBot(this.field(x, 'prototype').av)))) this.throws('TypeError');
        let t = (v.f & O) !== 0 || (f.f & O) !== 0 && this.customizes(f, 'hasInstance'), no = v.f !== 0;
        for (const o of v.o) {
          const r = this.isInstance(o, f);
          if (r !== false) t = true;
          if (r !== true) no = true;
        }
        return t && no ? BOOLEAN : t ? V.TRUE : V.FALSE;
      }
      case 'refine': {
        const v = val(0);
        if (i.x === 'instanceof' || i.x === '!instanceof') {
          const f = val(1);
          if (isBot(f)) return BOT;
          if (this.decides(f)) return v;
          const keep = v.o.filter(o => this.isInstance(o, f) !== (i.x !== 'instanceof'));
          return V.withFlags(v, i.x === 'instanceof' ? O : -1, keep.length === v.o.length ? v.o : keep);
        }
        if (i.a.length > 1 && isBot(val(1))) return BOT;
        if (i.x.endsWith('isarray')) {
          const of = val(1), is = of.f || of.o.length !== 1 || of.o[0].native !== 'Array' ? null : this.lookup(of.o[0], 'isArray');
          if (is && isBot(is)) return BOT;
          if (!is || is.f || is.o.length !== 1 || is.o[0].native !== 'Array.isArray') return v;
          return i.x[0] === '!' ? V.withFlags(v, -1, v.o.filter(x => x.kind !== 'array')) : V.withFlags(v, O | ARGS, v.o.filter(x => this.canBeArray(x)));
        }
        if (i.x[0] === '?') return this.guarded(c, i, v, i.x.slice(1), i.a[1].x, i.a.length > 2 ? val(2) : null);
        return V.refine(i.x, v, i.a.length > 1 ? val(1) : null);
      }

      case 'getprop':
        return this.getProp(c, i, this.recv(val(0), i), i.x);
      case 'setprop': this.setProp(c, i, this.recv(val(0), i), i.x, val(1)); return;
      case 'getelem': case 'setelem': if (this.watched && !constOf(val(1)) && val(0).o.includes(this.watched)) throw SHARED;
        if (val(1).sym) {
          const o = this.recv(val(0), i), k = symbolName(val(1).sym);
          if (i.op === 'getelem') return this.getProp(c, i, o, k);
          this.setProp(c, i, o, k, val(2));
          return;
        }
        if (i.op === 'getelem') return this.getElem(c, i, this.recv(val(0), i, val(1)), val(1), i.x === 'sure', c.fn.strict && ownReads(c.ssa).has(i));
        {
          const o = this.recv(val(0), i, val(1)), from = this.sameKey(c, i);
          // text that is appended to only grows in general arrays
          if (val(2).f & S && addsTo(i)) for (const x of o.o) if (x.kind === 'array') this.expose(x);
          if (from) this.copyNames(c, i, o, val(1), from); else this.setElem(c, i, o, val(1), val(2));
        }
        return;
      case 'delete': {
        const o = val(0), k = val(1);
        if (isBot(o) || isBot(k)) return BOT;
        const key = k.sym ? symbolName(k.sym) : constOf(k) ? String(constOf(k).v) : null;
        this.escape(k);
        if (o.f & O) { this.unknown(); if (key !== null) { this.gone(this.global, key); this.write(this.nameSlot(key), ANY); } }
        if (o.f & (NIL | S) || o.o.some(x => x.kind !== 'object' || !known(x) || x.loose)) this.throws('TypeError');
        for (const x of o.o) if (known(x)) {
          this.asking(x);
          if (this.field(x, key ?? '').fixed) { this.expose(x); this.throws('TypeError'); }
          // reads as undefined in a layout, right unless it is inherited
          if (x.kind !== 'object' || !named(key) || x.proto && (v => v.f !== U || v.o.length)(this.find(x, x.proto, key, c, i, x))) this.expose(x);
          if (x.kind === 'func') for (const n of [ 'name', 'length' ]) if (key === null || key === n) this.redefined(x, n, constAV(n === 'name' ? '' : 0));
          if (x.kind === 'array') this.write(x.elem, UNDEF);
          (x.deleted ??= new Set()).add(key);
          for (const f of x.fields.values()) if (f.exists) this.maybeGone(f);
        } else {
          this.alters(x, key);
          this.escape(objOf(x));
          if (key === this.ITERATOR && x === this.clsOf(this.realm.ArrayPrototype) && !this.noIterator) { this.noIterator = true; for (const n of this.implicit.readers) this.push(n); }
          this.removes(x, key);
        }
        return BOOLEAN;
      }
      case 'in': {
        const k = val(0), o = val(1);
        if (isBot(k) || isBot(o)) return BOT;
        const s = k.sym ? { v: symbolName(k.sym) } : constOf(k);
        let yes = (o.f & O) !== 0, no = yes;
        if (o.f & ~O) this.throws('TypeError');
        for (const x of o.o) {
          if (x.kind === 'array' && isTyped(x) && this.numbers(k) && o.o.every(y => y.kind === 'array') && isBot(this.read(x.extra))) { yes = no = true; continue; }
          const r = s && typeof s.v === 'string' && !/^\d|^__proto__$/.test(s.v) && !this.it.late.has(s.v) ? this.contains(x, s.v) : null;
          if (r === null) this.expose(x);
          if (r !== false) yes = true;
          if (r !== true) no = true;
        }
        this.escape(k);
        return yes && no ? BOOLEAN : yes ? V.TRUE : no ? V.FALSE : BOT;
      }
      case 'object': {
        const cls = this.siteCls('object', i.x.node, this.realm.ObjectPrototype);
        cls.keys ??= i.x.keys;
        let n = 0;
        for (const k of i.x.keys) {
          const f = this.field(cls, k);
          if (!f.exists) { this.there(f); for (const r of f.readers) this.push(r); }
          this.write(f, val(n++));
        }
        return objOf(cls);
      }
      case 'array': {
        const cls = this.arrayAt(i.x);
        cls.elem.of = cls;
        cls.most = Math.max(cls.most, i.a.length);
        cls.least = cls.least === -1 ? i.a.length : Math.min(cls.least, i.a.length); // a kind can be of several places, see mergeSites
        if (i.a.length > 8 || !i.a.length || cls.at && cls.at.length !== i.a.length || i.a.some(x => x.x === HOLE)) this.mix(cls);
        if (!cls.changed) cls.at ??= i.a.map((_, n) => { const s = new Slot(`${cls.name}[${n}]`); s.part = cls.elem; return s; });
        for (let n = 0; n < i.a.length; n++) {
          this.write(cls.elem, i.a[n].x === HOLE ? UNDEF : val(n), true);
          if (cls.at) this.write(cls.at[n], val(n));
        }
        // only general arrays know a hole from undefined
        if (i.a.some(x => x.x === HOLE)) this.loosen(cls);
        return objOf(cls);
      }
      case 'regexp': {
        const cls = this.siteCls('regexp', i.x, this.realm.RegExpPrototype);
        cls.source = i.x.regex.pattern;
        cls.flags = [ ...i.x.regex.flags ].sort().join('');
        if (!canMatch(cls.source, cls.flags) || this.root.matches) this.expose(cls);
        const f = this.field(cls, 'lastIndex');
        this.there(f);
        this.write(f, constAV(0));
        return objOf(cls);
      }
      case 'forinkeys': {
        const v = val(0), cls = this.arrayAt(i.x, 'keys');
        if (v.f & O) this.write(cls.elem, STRING);
        if (v.f & S) this.write(cls.elem, STRING);
        for (const o of v.o) {
          if (o.kind !== 'array' && o.kind !== 'object') this.expose(o);
          (o.enumerated ??= new Set()).add(this.now);
          const named = o.kind === 'array' && !o.loose && (o.match || !isBot(this.read(o.extra)) || [ ...o.fields.values() ].some(f => f.exists && f.e !== false && !isPrivate(f.name) && !isSymbolName(f.name)));
          if (o.loose || o.kind === 'array') { this.write(cls.elem, STRING); if (!o.loose && (named || this.keysOf(o.proto) === null)) this.expose(o); continue; }
          const keys = this.keysOf(o, [], i.x._own);
          if (keys) for (const k of keys) this.write(cls.elem, constAV(k));
            else { this.expose(o); this.write(cls.elem, STRING); } // listing names calls nothing
        }
        return objOf(cls);
      }
      case 'forinhas': {
        const v = val(0);
        if (isBot(v) || isBot(val(1))) return BOT;
        for (const o of v.o) (o.enumerated ??= new Set()).add(this.now);
        return v.f & O || v.o.some(o => o.loose || o.kind !== 'object') ? BOOLEAN : V.TRUE;
      }
      case 'rt': return this.helper(c, i, i.a.map(x => c.vals[x.id]));
      case 'intrinsic': {
        const list = i.a.map((_, n) => val(n));
        if (list.some(isBot)) return BOT;
        if (!/^fast/.test(i.x.path)) for (const v of list) this.escape(v);
        const r = i.t ? knownAs(i.t) : this.libraryOp(c, i);
        if (r.f & O) this.unknown();
        return r;
      }
      case 'rawc':
        i.takers ??= takers(i.x.quasi);
        i.a.forEach((x, n) => {
          const v = c.vals[x.id];
          if (V.isBot(v) || READS_NUMBER.test(i.takers[n])) return;
          if (READS_BYTES.test(i.takers[n])) for (const o of v.o) this.expose(o); else this.escape(v);
        });
        this.unknown();
        for (const x of i.uses) this.push(this.node(c, x));
        return UNDEF;

      case 'class': {
        const f = val(0);
        if (isBot(f)) return BOT;
        if (i.a.length === 1) return f;
        const sup = val(1);
        if (isBot(sup)) return BOT;
        for (const x of f.o) {
          // the same code extends a class it made itself
          const again = this.loops(x, sup.o);
          if (again) { this.loosen(x); this.escape(sup); }
          const p = this.protoOf(x);
          x.protoSlot ??= new Slot('super');
          p.protoSlot ??= new Slot('super.prototype');
          for (const y of [ x, p ]) if (y.leaked) this.looseSlot(y.protoSlot, true); else if (y.loose) this.exposeSlot(y.protoSlot, true);
          let unknown = again || (sup.f & O) !== 0;
          if (!again) {
            if (sup.f & N) this.write(x.protoSlot, this.avOf(this.realm.FunctionPrototype));
            if (sup.f & ~(O | N)) this.throws('TypeError');
            for (const s of sup.o) {
              const q = this.lookup(s, 'prototype');
              // one class can be many made by the same code, what it extends can be another of those
              if (this.loops(x, [ s ]) || this.loops(p, q.o)) { unknown = true; continue; }
              this.write(x.protoSlot, objOf(s, s.single));
              this.write(p.protoSlot, q.f & (ANY.f & ~(O | N)) && !q.o.length ? OBJECT : V.withFlags(q, O));
            }
          }
          if (unknown && !(x.protoSlot.av.f & O)) {
            this.write(x.protoSlot, OBJECT);
            this.write(p.protoSlot, OBJECT);
            for (const y of this.classes) if (y.loose && this.fromUnknown(y)) this.loosen(y);
          }
        }
        return f;
      }
      case 'protoof': {
        let r = BOT;
        for (const x of val(0).o) r = join(r, objOf(this.protoOf(x)));
        return r;
      }
      case 'defprop': this.define(val(0), i.x, val(1), true); return;
      case 'defmethod': this.method(val(0), i.x, val(1)); return;

      case 'await': {
        const v = val(0);
        let r = V.withFlags(v, ~O, []);
        if (v.f & O) { this.unknown(); r = ANY; }
        for (const o of v.o) r = join(r, this.awaited(o));
        return r;
      }
      case 'yield': case 'yieldstar': {
        if (isBot(val(0))) return BOT;
        if (c.fn.async) this.escape(val(0));
          else if (i.op === 'yield') this.write(this.generated(c).gives, val(0));
          else { this.escape(val(0)); this.write(this.generated(c).gives, ANY); }
        this.unknown();
        return ANY;
      }
      case 'genstart': return;

      case 'call': {
        const f = val(0);
        if (isBot(f)) return BOT;
        return this.invoke(c, i, f, val(1), i.a.slice(2).map(x => c.vals[x.id]), i.a.slice(2).map(litOf));
      }
      case 'callspread': return i.x.on ? isBot(val(0)) || isBot(val(1)) ? BOT : this.appliedTo(c, i, val(0), val(1), val(2)) : this.spreadCall(c, i, val(0), val(1), val(2));
      case 'callm': {
        const o = this.recv(val(0), i);
        if (isBot(o)) return BOT;
        if ((i.x.key === 'then' || i.x.key === 'catch' || i.x.key === 'finally') && (o.f & O || o.o.some(x => !isTyped(x)))) this.promised();
        const args = i.a.slice(1).map(x => c.vals[x.id]);
        if (args.some(isBot)) return BOT;
        let r = BOT;
        if (i.x.key === 'next' && !args.length && !(o.f & ~NIL) && o.o.length && o.o.every(x => x.gives && !x.leaked)) {
          this.node(c, i).outside = true;
          const x = this.siteCls('object', i.x.node, this.realm.ObjectPrototype, 'step');
          this.expose(x);
          this.writeField(this.field(x, 'value'), o.o.reduce((r, y) => join(join(r, this.read(y.gives)), y.body ? this.read(y.body.ret) : BOT), UNDEF), true);
          if (o.o.some(y => y.body)) this.unknown();
          this.writeField(this.field(x, 'done'), BOOLEAN, true);
          for (const y of o.o) this.asking(y);
          return objOf(x);
        }
        if (this.given.has(i.x.key) && general(o)) this.giveOut(i.x.key, null, this.realm.global);
        let known = o;
        if (o.f & O) {
          namingOfAny(this, i.x.key, o, args);
          const own = methodOfAny(this, c, i, i.x.key, args);
          if (!this.frozen) this.node(c, i).byName = own !== null;
          r = own ?? this.callNamed(i.x.key, args, V.withFlags(ANY, -1));
          this.throws('TypeError');
          for (const x of o.o) if (!isTyped(x)) r = join(r, this.methodOf(c, i, this.lookup(x, i.x.key, c, i), objOf(x, x.single), args, i.x.key));
          known = V.withFlags(o, 0, o.o.filter(isTyped));
        }
        let list = this.methods(c, known, i.x.key, i);
        if (this.mixedMethods(list)) {
          this.giveOut(i.x.key);
          const rest = list.filter(([ v ]) => !v.o.length || !isTyped(v.o[0])), all = rest.map(([ recv, f ]) => this.methodOf(c, i, f, recv, args, i.x.key));
          this.node(c, i).outside = true;
          r = all.reduce((x, y) => join(x, y), r);
          list = list.filter(x => !rest.includes(x));
        }
        // general code calls them all in one go, so they are followed together. call and apply run what they are asked on
        const [ first, ...more ] = list.filter(([ v ]) => v.o.length && !isTyped(v.o[0]));
        if (more.length) list = [ ...list.filter(x => x !== first && !more.includes(x)), more.reduce((x, y) => [ join(x[0], y[0]), join(x[1], y[1]) ], first) ];
        for (const [ recv, f ] of list) r = join(r, this.invoke(c, i, f, recv, args, i.a.slice(1).map(litOf)));
        // which of the language's functions it can be is not told apart at runtime
        if (!this.frozen && this.node(c, i).named && this.node(c, i).others) this.callUnknown(args);
        return r;
      }
      case 'new': {
        const f = val(0);
        if (isBot(f)) return BOT;
        const args = i.a.slice(1).map(x => c.vals[x.id]);
        if (args.some(isBot)) return BOT;
        return this.construct(c, i, f, args, i.a.slice(1).map(litOf));
      }
      case 'newspread': {
        const f = val(0), list = val(1);
        if (isBot(f) || isBot(list)) return BOT;
        const e = list.o.reduce((r, x) => join(r, this.read(x.elem)), UNDEF);
        for (const x of f.o) if (x.kind === 'native') this.escape(list);
        this.countless(f, e);
        for (const x of [ ...f.o, ...list.o ]) this.asking(x);
        if (!list.o.every(isTyped)) for (const x of f.o) if (x.kind === 'func') this.expose(x);
        return this.construct(c, i, f, this.manyArgs(f, e), null, true);
      }
      case 'super': case 'superspread': {
        const parent = val(0);
        if (isBot(parent)) return BOT;
        let args = i.a.slice(2).map(x => c.vals[x.id]), given = args;
        if (args.some(isBot)) return BOT;
        if (i.op === 'superspread') {
          if (this.callsAny(parent) || parent.o.some(x => x.kind === 'native')) this.escape(args[0]);
          const e = args[0].o.reduce((r, x) => join(r, this.read(x.elem)), UNDEF);
          this.countless(parent, e);
          args = this.manyArgs(parent, e);
          given = [ e, e ]; // builtins have no parameters to count
        }
        const made = V.withFlags(this.read(c.thisv), O), leak = () => { for (const x of made.o) this.loosen(x); };
        let r = BOT;
        if (this.callsAny(parent)) { this.escape(parent); this.callUnknown(args); leak(); r = made; }
        if (parent.f & ~O) this.throws('TypeError');
        for (const x of parent.o) {
          if (ERRORS.includes(x.native) && made.o.length && !(made.f & O) && made.o.every(known)) {
            const cause = fails(this, given);
            for (const y of made.o) {
              for (const k of [ 'message', 'stack' ]) this.writeField(this.field(y, k), STRING);
              if (given.length > 1) this.writeField(this.field(y, 'cause'), cause);
              this.expose(y);
            }
            r = join(r, made);
            continue;
          }
          if (x.kind === 'native') { this.callUnknown(args); leak(); r = join(r, made); continue; }
          if (x.kind !== 'func' || !x.fn.constructs) { this.throws('TypeError'); continue; }
          const list = i.op === 'superspread' ? val(2) : null;
          if (list && this.now) for (const y of list.o) (y.askers ??= new Set()).add(this.now);
          const general = list && !list.o.every(isTyped);
          if (general) this.expose(x);
          const ret = general ? this.callKnown([ x ], made, args, this.read(c.newt)) : this.invoke(c, i, objOf(x, x.single), made, args, null, this.read(c.newt));
          if (ret.f & ~O) r = join(r, made);
          // it can have its fields already, derived constructors handle that themselves
          if (x.fn.kind !== 'derived') for (const y of ret.o) this.expose(y);
          if (ret.o.length || ret.f & O) r = join(r, V.withFlags(ret, O));
        }
        return r;
      }
    }
    throw new Error('op ' + i.op);
  }

  // the fast version assumes an object, or a string when only those have the method
  recv(v, i, k) { v = this.willing(v); return this.assume ? this.likely(v, i, k) : v; }
  likely(v, i, k) {
    if (!v.o.length || v.f & O || v.o.some(x => x.loose && !x.realm)) return v;
    const method = i.op === 'callm' ? i.x.key : null;
    if (method && v.f & S && v.o.every(x => !this.lookup(x, method).o.length)) return V.withFlags(v, S, []);
    let list = v.o;
    if (k) { if (k.f & NUM) list = v.o.filter(x => x.kind === 'array'); }
      else if (method) list = v.o.filter(x => this.lookup(x, method).o.length);
      else if (!tested(i)) list = v.o.filter(x => this.finds(x, i.x));
    // only typed ones can be told from the rest
    if (!(list.length ? list : v.o).every(isTyped)) return v;
    if (list.length && list.length < v.o.length) return V.withFlags(v, 0, list);
    return v.f & ~NIL ? V.withFlags(v, 0) : v;
  }
  listing(o) { if (this.now && !this.frozen) (o.enumerated ??= new Set()).add(this.now); return true; }
  finds(o, key) {
    if (key === 'length' && (o.kind === 'array' || o.kind === 'func')) return true;
    let found = false;
    const all = this.upward(o, p => { found ||= this.field(p, key).exists || p.anything; });
    return found || !all;
  }

  memSlot(c, b) {
    let s = c.mem.get(b);
    if (!s) {
      c.mem.set(b, s = new Slot(b.name));
      if (b.kind !== 'param' && b.kind !== 'catch') s.av = UNDEF;
      s.starts = s.av;
    }
    return s;
  }

  throws(name) { this.write(this.thrown, objOf(this.errorCls(name))); }
  unknown() { this.write(this.thrown, ANY); }
  callUnknown(args) {
    for (const x of args) {
      this.escape(x);
      if (x.f === ARGS && !this.frozen) for (const s of this.now.c.args) this.escape(this.read(s));
    }
    this.unknown();
    return ANY;
  }

  constructed(x, at, i) {
    const f = this.field(x, 'prototype'), p = this.read(f);
    const none = p.f && !(p.f & O) && !p.o.length;
    if ((none || p.f === 0 && p.o.length === 1) && !(f.loose && !f.keep)) {
      const q = none ? this.ObjectPrototype : p.o[0];
      const own = this.split?.has(maker(x)) ? this.placed(x, q, at, i) : null;
      if (own) return own;
      if (at?.generic && Prefs.names) {
        const c = this.keyed('new ' + q.id + ' general', () => this.newCls('object', q, x.fn.name || 'object'));
        c.alloc = c.ctor = true;
        c.site = 'general';
        c.by = x;
        if (!q.single) c.owner = q;
        return c;
      }
      if (p.inst instanceof HObj && q.single === p.inst) {
        const c = this.instanceOf(p.inst);
        c.alloc = true;
        return c;
      }
      const c = this.keyed('new ' + q.id + 'r', () => this.newCls('object', q, x.fn.name || 'object'));
      c.alloc = c.ctor = true;
      c.owner = q;
      return c;
    }
    const c = this.keyed('new of ' + x.id, () => {
      const c = this.newCls('object', null, x.fn.name || 'object');
      c.protoSlot = f;
      c.owner = x;
      return c;
    });
    c.alloc = c.ctor = true;
    if (f.loose && !f.keep || p.f & ~O) this.loosen(c); else if (f.loose) this.expose(c);
    return c;
  }
  // null when there are too many
  placed(x, q, c, i) {
    const site = `${c.fn.id} ${i.id}`;
    let ctx = this.context(c), depth = 0;
    // the same kind made at the same place inside itself is one
    for (let p = ctx; p; p = p.ctx, depth++) if (p.site === site && p.by === x) return p;
    if (depth > 4) ctx = null;
    const key = `new ${q.id} at ${site}${ctx ? ' in ' + ctx.id : ''}`;
    let k = this.byKey.get(key);
    if (k) return k;
    const n = this.contexts.get(maker(x)) ?? 0;
    if (n >= CONTEXTS || this.frozen) return null;
    this.contexts.set(maker(x), n + 1);
    k = this.keyed(key, () => this.newCls('object', q, x.fn.name || 'object'));
    k.alloc = k.ctor = true;
    k.site = site;
    k.by = x;
    k.ctx = ctx;
    if (!q.single) k.owner = q;
    return k;
  }
  construct(c, i, f, args, lits, many = false) {
    let r = BOT;
    f = this.willing(f);
    const natives = !(f.f & O) && f.o.length > 1 && f.o.every(x => x.kind === 'native' && x.native !== '*');
    if (natives) for (const x of f.o) r = join(r, generalCall(this, c, i, x.native, UNDEF, args, true));
      else if (f.f & O || f.o.filter(x => !isTyped(x)).length > 1 || many && f.o.some(x => x.kind === 'func' && !isTyped(x))) {
        // an unknown one gets the arguments, not the others it could have been
        if (f.f & O || f.o.some(x => x.kind === 'host' || x.native === '*')) {
          for (const x of f.o) if (x.kind === 'func') this.expose(x);
          this.callUnknown(args);
          r = OBJECT;
        }
        for (const x of f.o.filter(x => !isTyped(x) && x.kind !== 'host' && x.native !== '*')) if (x.kind === 'native') r = join(r, generalCall(this, c, i, x.native, UNDEF, args, true));
          else if (x.kind === 'func' && x.fn.constructs) {
            const cls = this.constructed(x, c, i);
            this.expose(cls);
            const ret = this.callKnown([ x ], objOf(cls), args, objOf(x));
            r = join(r, objOf(cls));
            if (ret.o.length || ret.f & O) r = join(r, V.withFlags(ret, O));
          } else this.throws('TypeError');
      }
    if (f.f & ~O) this.throws('TypeError');
    if (!natives) for (const x of r !== BOT ? f.o.filter(isTyped) : f.o) {
      if (x.kind === 'native') { r = join(r, many ? (this.callUnknown(args), OBJECT) : this.native(c, i, x.native, UNDEF, args, true)); continue; }
      if (x.kind === 'host') { r = join(r, OBJECT); this.callUnknown([ objOf(x), ...args ]); continue; }
      if (x.kind !== 'func' || !x.fn.constructs) { this.throws('TypeError'); continue; }
      const cls = this.constructed(x, c, i);
      const ret = this.invoke(c, i, objOf(x, x.single), objOf(cls), args, lits, objOf(x, x.single));
      if (ret.f & ~O) r = join(r, objOf(cls));
      if (ret.o.length || ret.f & O) r = join(r, V.withFlags(ret, O));
    }
    return r;
  }
  // null when unknown, SOME when another of the class can be one
  isInstance(o, f) {
    if (f.f & O || o.leaked && o.kind === 'object' || f.o.some(x => this.has(x, this.HAS_INSTANCE))) return null;
    let any;
    for (const x of f.o) {
      if (x.kind !== 'func' && x.kind !== 'native') return null;
      const s = this.field(x, 'prototype'), p = this.read(s);
      if (p.f || p.o.length !== 1 || s.absent || s.loose && !s.keep) return null;
      const r = this.inherits(o, p.o[0]);
      if (r === null || any !== undefined && any !== r) return null;
      any = r;
    }
    return any ?? null;
  }
  inherits(o, target) {
    if (!o.realm) this.asking(o);
    const list = this.protosOf(o);
    if (list === null) return null;
    if (o.protoSlot && (!list.length || o.protoSlot.av.f & N)) return null;
    let any;
    for (const p of list) {
      const r = p === target ? target.single ? true : SOME : this.inherits(p, target);
      if (r === null || any !== undefined && any !== r) return null;
      any = r;
    }
    return any ?? false;
  }
  // null when it depends
  contains(o, key) {
    const f = this.field(o, key);
    this.read(f);
    if (o.leaked && !o.realm || (o.kind === 'array' || o.kind === 'func') && (key === 'length' || key === 'name')) return null;
    if (f.exists) return f.absent ? null : true;
    if (o.realm && (o.single?.unknown?.has(key) || isSymbolName(key) && o.single?.ownSymbols?.has(key))) return o.deleted ? null : true;
    if (o.realm && isSymbolName(key) && !o.single?.ownSymbols) return null;
    if (o === this.global && this.realm.globals.has(key) && !o.deleted?.has(key)) return true;
    if (o === this.global && this.realm.lacks(key)) return null;
    if (this.wild(o, key) || this.inExtra(o, key)) return null;
    if (o.realm) this.asking(o);
    if (o.realm && (o.anyName || !isBot(this.read(this.nameSlot(key))))) return null;
    const list = this.protosOf(o);
    if (list === null) return null;
    let any;
    for (const p of list) {
      const r = this.contains(p, key);
      if (r === null || any !== undefined && any !== r) return null;
      any = r;
    }
    return any ?? false;
  }
  numbers(k) { return (k.f & NUM) !== 0 && !(k.f & ~(NUM | NZ)) && !k.o.length; }
  // enumerable keys, own then inherited. null when unknown
  keysOf(o, out = [], own = false, hidden = new Set()) {
    this.anyKey(o);
    if (o === this.watched) throw SHARED;
    if (o.insts.length > 1) this.ownFields(o); // one can lack what another has
    const from = out.length;
    const hides = k => out.includes(k) || hidden.has(k) || isPrivate(k) || isSymbolName(k);
    for (const x of o.insts) for (const [ k, q ] of x.props) if ((q.e || own === 'all') && !hides(k)) { if (q.at) return null; out.push(k); }
    if (o.keys) for (const k of o.keys) if (!hides(k)) out.push(k);
    for (const [ k, f ] of o.fields) if (f.exists && (f.e || own === 'all') && !hides(k)) {
      if (o.realm && f.absent) { o.listed = true; (o.enumerated ??= new Set()).add(this.now); return null; }
      out.push(k);
    }
    const more = out.splice(from), at = k => /^(0|[1-9]\d{0,9})$/.test(k) && +k < 4294967295;
    out.push(...more.filter(at).sort((x, y) => x - y), ...more.filter(k => !at(k)));
    if (this.now) (o.enumerated ??= new Set()).add(this.now);
    o.listed = true;
    if (o.realm) this.asking(o);
    if (o.realm ? o.anyName : o.loose) return null;
    if (own) return out;
    const list = this.protosOf(o);
    if (list === null) return null;
    // what is not enumerable hides inherited ones too
    for (const [ k, f ] of o.fields) if (f.exists && !f.e && !f.absent) hidden.add(k);
    for (const p of list) if (!this.keysOf(p, out, false, hidden)) return null;
    return out;
  }

  // what a value can be after a test of one of its properties
  guarded(c, i, v, test, key, to) {
    const can = r => {
      const k = to && test[0] === '!' ? constOf(r) : null;
      return !isBot(r) && !(k && k.v === constOf(to).v) && !isBot(V.refine(test, r, to));
    };
    const has = x => can(this.lookup(x, key, c, i));
    // x?.key of these is undefined
    let f = can(UNDEF) ? v.f : v.f & ~NIL;
    for (const k of [ S, NUM | NZ, BOOL, BIG, SYM ]) if (f & k && !this.primitiveProto(f & k).some(has)) f &= ~k;
    const o = v.o.filter(has);
    return V.withFlags(v, f, o.length === v.o.length ? v.o : o);
  }
  primitiveProto(f) {
    const out = [];
    if (f & S) out.push(this.clsOf(this.realm.StringPrototype));
    if (f & NUM) out.push(this.clsOf(this.realm.NumberPrototype));
    if (f & BOOL) out.push(this.clsOf(this.realm.BooleanPrototype));
    if (f & BIG) out.push(this.clsOf(this.realm.BigIntPrototype));
    if (f & SYM) out.push(this.clsOf(this.realm.SymbolPrototype));
    return out;
  }
  givesSelf(o) {
    if (o.kind !== 'func' || o.leaked) return false;
    for (let p = o; p; p = p.proto) {
      if (p.realm) return !!p.single?.ownSymbols?.has(this.SPECIES);
      if (p.protoSlot || this.field(p, this.SPECIES).exists) return false;
    }
    return false;
  }
  redefined(o, key, v) {
    const f = this.field(o, key);
    if (!f.exists) f.late = true;
    this.writeField(f, v, true);
  }
  // recv: what getters are called on
  lookup(o, key, c = null, i = null, recv = o) {
    if (o.moved) { this.unknown(); return ANY; }
    if (key === 'length') {
      if (o.kind === 'array') return o.leaked ? this.read(this.lengths) : LENGTH;
    }
    if (o.kind === 'func' && (key === 'name' || key === 'length')) {
      const f = this.field(o, key), own = key === 'name' ? STRING : constAV(o.fn.length);
      this.read(f);
      if (!f.exists) return own;
      if (f.late) return join(own, this.find(o, o, key, c, i, recv));
    }
    if (key === '__proto__') { this.loosen(o); return ANY; }
    if (o.match && !o.leaked && (key === 'index' || key === 'input')) {
      o.asked = true;
      this.asking(o);
      const f = this.field(o, key), own = key === 'index' ? LENGTH : STRING, late = this.read(o.extra);
      this.read(f);
      if (!f.exists && !o.deleted && !o.anyText) return own;
      if (o.matched && !o.anyText) return this.find(o, o, key, c, i, recv);
      // a layout has no room for another one
      this.expose(o);
      return join(join(join(own, UNDEF), o.anyText ? late : BOT), this.find(o, o, key, c, i, recv));
    }
    if (o.match && isTyped(o)) {
      if (key === 'groups' && !o.named && this.now) (o.unnamed ??= new Set()).add(this.now);
      if (key === 'indices' || key === 'groups' && !o.named) return UNDEF;
      if (key === 'groups') this.expose(o);
    }
    if (o.gives) { this.loosen(o); this.unknown(); return ANY; }
    if (key === this.SPECIES && this.givesSelf(o)) return objOf(o, o.single);
    if (o.kind === 'regexp') this.asking(o);
    if (o.kind === 'regexp' && !o.leaked && (key === 'source' || key === 'flags' || FLAGS[key])) {
      const e = o.single ?? o;
      if (e.source === undefined) return FLAGS[key] ? BOOLEAN : STRING;
      return constAV(FLAGS[key] ? e.flags.includes(FLAGS[key]) : key === 'source' ? e.source : e.flags);
    }
    if (o.kind === 'native' && (key === 'name' || key === 'length')) { const f = this.field(o, key); this.read(f); if (!f.exists) return key === 'name' ? STRING : V.NUMBER; }
    if (o.bound && !o.leaked && (key === 'name' || key === 'length') && !this.field(o, key).exists) return key === 'name' ? STRING : V.NUMBER;
    return this.find(o, o, key, c, i, recv);
  }
  // only what surely isn't an array is false
  canBeArray(x) {
    if (x.kind !== 'object' || !known(x) || x.protoSlot) return x.kind !== 'func' && x.kind !== 'native' && x.kind !== 'regexp';
    // what a class inherits from stays, the runtime sees to it
    for (let p = x.proto; p; p = p.proto) {
      this.asking(p);
      if (p === this.clsOf(this.realm.ArrayPrototype) || p.protoSlot || !p.realm && !known(p) && !(Prefs.names && p.single?.protoOf && !p.moved)) return true;
    }
    return false;
  }
  // a class's prototype in unknown hands gets no new names, the runtime sees to it
  nameless(p, o, f) {
    return Prefs.names && p !== o && p.leaked && !p.realm && !!p.single?.protoOf && !f.exists && !isAltered(p, f.name) && !p.anyName && !p.anyAccess && !p.protoSlot && !p.moved && !(p.anySymbol && isSymbolName(f.name)) && WATCHED.test(f.name);
  }
  // the names of such a prototype that were taken to stay as they are
  takenNames(p) {
    if (!Prefs.names || !p.leaked || p.realm || !p.single?.protoOf) return null;
    const out = [ ...p.fields.values() ].filter(f => typeof f.name === 'string' && !isPrivate(f.name) && (f.method ? !f.absent && !p.anyAccess && !((this.names.get(f.name)?.av ?? BOT).f & O) : this.nameless(p, null, f))).map(f => f.name);
    return out.length ? { names: out, chain: !p.moved && !p.protoSlot } : null;
  }
  // a prototype in the general form whose property is one thing, or not there: objects with a layout need not look at it
  stays(p, f, r) {
    if (f.method && !p.anyAccess && !p.protoSlot) return !f.absent && V.isStatic(r) && isBot(this.read(this.nameSlot(f.name)));
    if (this.nameless(p, null, f)) return true;
    if (!known(p) || !p.single || p.extra || p.anyAccess || p.protoSlot) return false;
    if (!f.exists) return true;
    if (f.absent || f.accessor && f.maybe) return false;
    return f.accessor ? isBot(r) && [ f.getter, f.setter ].every(s => !s || (x => isBot(x) || V.isStatic(x))(this.read(s))) : isBot(r) || V.isStatic(r);
  }
  find(o, p, key, c, i, recv) {
    if (key === 'length' && p === o && p.kind === 'host' && p.type in V.ELEMENTS) return LENGTH;
    if (key === 'size' && p === o && p.kind === 'host' && (p.type === 'Map' || p.type === 'Set')) return LENGTH;
    const f = this.field(p, key);
    let r = this.read(f);
    if (p === o && this.inExtra(p, key)) return join(join(r, this.read(p.extra)), UNDEF);
    if (p.kind === 'array' && f.exists) { const late = this.read(p.extra); if (p.anyText) r = join(r, late); }
    if (p.loose && p !== o && !p.realm && !o.realm && !this.stays(p, f, r)) this.expose(o);
    // a class's own prototype: nothing can replace it
    if (p.leaked && !p.realm && p.fn?.cls && key === 'prototype' && f.exists && !f.accessor && !f.absent) return r;
    if (p.realm) this.asking(p);
    if (p.realm && p.kind === 'native') {
      // what one of them gets while it isn't known which can be on any. a name the program gives none is taken not to come from elsewhere, the runtime sees to it
      const watched = Prefs.names && WATCHED.test(key) && (!p.anyName || p.native === '*'), v = watched ? this.read(this.wildSlot(key)) : this.wildAt(key);
      if (watched && isBot(v) && !f.exists) this.bare.add(key); else r = join(r, p.leaked ? join(v, this.read(this.nameSlot(key))) : v);
      if (p.native === '*') r = join(r, join(this.read(this.onNative(key)), this.read(this.onNative(null))));
      if (!f.exists && !isBot(r)) r = join(r, UNDEF);
    } else if (p.loose && (p.realm || p.leaked)) {
      // a name only known at runtime can have been this one
      const any = p.anyName && (!f.exists || f.redefined);
      if (p.realm && p !== this.global && !p.leaked) {
        // logging is often wrapped method by method
        if (p.single === this.realm.globals.get('console') && !isBot(this.wildAt(key))) return ANY;
        if (any || !f.exists && p === o && p.kind !== 'object') { const v = this.wildAt(key); if (any || !isBot(v)) r = join(join(r, v), UNDEF); }
      } else if (p.realm) {
        // the language's methods are taken not to be replaced without naming them
        const n = any || !f.exists && p === o ? join(this.read(this.nameSlot(key)), this.wildAt(key)) : this.read(this.nameSlot(key));
        if (!f.exists && !isBot(n)) r = join(n, UNDEF);
          else r = join(r, n);
      } else {
        if (p === o && p.kind !== 'object' && p.proto?.realm && !p.protoSlot && !f.exists) {
          const q = this.find(o, p.proto, key, c, i, recv);
          this.asking(p);
          if (q.o.length === 1 && q.f === 0 && q.o[0].kind === 'native') return join(join(q, this.read(this.nameSlot(key))), p.puts ? this.read(p.puts) : BOT);
        }
        const n = f.method ? this.read(this.nameSlot(key)) : null;
        if (n && !(n.f & O)) return join(r, n);
        if (n || !this.nameless(p, o, f)) { this.unknown(); return join(join(this.anything(key), n ? join(r, n) : BOT), this.handed(p, key, recv)); }
      }
    }
    if (p === this.global && !f.exists) {
      const g = this.realm.globals;
      if (g.has(key)) return this.avOf(g.get(key));
      if (this.realm.lacks(key)) return ANY;
    }
    if (p.realm && !f.exists && isSymbolName(key) && (!p.single?.ownSymbols || p.single.ownSymbols.has(key))) return ANY;
    if (p.single?.unknown?.has(key)) return f.exists && !f.accessor ? join(ANY, r) : ANY;
    // under a name only known at runtime, also in place of what is there. a setter alone reads as undefined
    let late = BOT;
    if (p.anyAccess && this.wild(p, key)) { const g = this.read(p.anyAccess.getter); late = isBot(g) ? UNDEF : join(UNDEF, this.callBack(g, objOf(recv, recv.single), [])); }
    if (f.exists) {
      if (f.accessor) {
        const g = this.read(f.getter);
        if (!c) r = ANY;
          else r = join(r, isBot(g) ? UNDEF : recv.loose && (known(recv) || recv.realm) || o !== recv && o.loose ? this.callBack(g, objOf(recv, recv.single), []) : this.invoke(c, i, g, objOf(recv, recv.single), []));
      }
      if (!f.absent && !(f.accessor && f.maybe)) return join(r, late);
    } else if (!p.realm) r = this.wild(p, key) ? this.read(p.extra) : BOT;
    r = join(r, late);
    const list = this.protosOf(p);
    if (list === null) { this.unknown(); return join(r, this.anything(key)); }
    if (p.protoSlot && !list.length) return p.protoSlot.av.f & N ? join(r, UNDEF) : r;
    let up = list.length ? BOT : UNDEF;
    for (const q of list) up = join(up, this.find(o, q, key, c, i, recv));
    if (p.protoSlot && p.protoSlot.av.f & N) up = join(up, UNDEF);
    return join(r, up);
  }
  onNative(key) {
    let s = this.onNatives.get(key);
    if (!s) this.onNatives.set(key, s = new Slot('on natives ' + key));
    return s;
  }
  // key: null for any
  wildAt(key) {
    let r = this.read(this.wildNames);
    for (const k of key === null ? [ '' ] : NUMBERED_NAME.test(key) ? [ key, '1' ] : [ key ]) r = join(r, this.read(this.wildSlot(k)));
    return r;
  }
  wildSlot(key) {
    let s = this.wilds.get(key);
    if (!s) this.wilds.set(key, s = new Slot('realm.' + key));
    return s;
  }
  giveWild(k, v) {
    const n = constOf(k);
    this.write(typeof n?.v === 'string' ? this.wildSlot(n.v) : V.numberedKey(k) ? this.wildSlot('1') : this.wildNames, v);
    this.write(this.wildSlot(''), v);
  }
  anything(key = null) { return join(ANY, this.inRuntime() ? this.read(this.wildSeen) : this.wildAt(key)); }
  inRuntime() { return this.it.runtime.has(this.now?.c.fn.unit); }
  // runtime modules only see objects passed to them
  seeWild(x) {
    if (x) this.wildOn.add(x);
    const { av } = this.wildSlot('');
    if (isBot(av)) return;
    const seen = x => x.leaked || [ ...x.single?.props.values() ?? [] ].some(p => this.byObj.get(p.v)?.leaked);
    if ([ ...this.wildOn ].some(seen)) this.write(this.wildSeen, av);
  }
  getProp(c, i, o, key) {
    if (this.given.has(key) && general(o)) this.giveOut(key, null, this.realm.global);
    let r = BOT;
    if (o.f & O) {
      this.readsGiver(key);
      this.unknown(); r = this.anything(key);
    }
    if (o.f & ARGS) r = join(r, c.argcs ? LENGTH : constAV(c.argc));
    if (o.f & S && key === 'length') {
      if (o.s) for (const s of o.s) r = join(r, constAV(s.length));
        else r = join(r, LENGTH);
      if (o.f & (NUM | BOOL | BIG | SYM)) r = join(r, UNDEF);
    } else for (const p of this.primitiveProto(o.f)) r = join(r, this.lookup(p, key));
    if (o.f & NIL) this.throws('TypeError');
    if (isPrivate(key)) {
      if (o.f) this.throws('TypeError');
      for (const x of o.o) if (this.owns(x, key)) r = join(r, this.lookup(x, key, c, i)); else this.throws('TypeError');
      return r;
    }
    for (const x of o.o) r = join(r, this.lookup(x, key, c, i));
    return r;
  }
  owns(x, key) {
    const f = this.field(x, key);
    this.read(f);
    return f.exists || x.leaked;
  }
  setProp(c, i, o, key, v) {
    if (isBot(v)) return;
    if (isPrivate(key)) {
      this.throws('TypeError');
      const list = o.o.filter(x => this.owns(x, key));
      if (list.length < o.o.length) o = V.withFlags(o, -1, list);
    }
    if (o.f & NIL) this.throws('TypeError');
    if (o.f & O) { this.escape(v, key); this.writeName(key, v); this.unknown(); if (key === 'length') this.long(v); if (key === '__proto__') this.accessFrom(v); }
    if (o.f & (S | NUM | BOOL | BIG | SYM)) this.throws('TypeError');
    for (const x of o.o) if (x.kind === 'host' && !x.realm) this.loosen(x);
    for (const x of o.o) {
      if (x.kind === 'array' && key === 'length' && (v.f & ~(NUM | NZ) || v.o.length)) this.loosen(x);
      if (x.kind === 'array' && key === 'length') {
        this.stretch(x, v);
        this.resizes(x); this.write(x.elem, UNDEF); this.escape(v); continue; }
      if (key === '__proto__') this.loosen(x);
      if (x.loose && !x.realm && !known(x)) {
        const f = this.field(x, key);
        if (this.now && x.enumerated && !f.exists) for (const n of x.enumerated) this.push(n);
        if (!f.exists && x.kind !== 'object') { this.there(f); for (const r of f.readers) this.push(r); }
        if (f.method) this.write(f, v); else this.alters(x, key);
        this.escape(v, key);
        this.unknown();
        continue;
      }
      if (x.native === '*') { this.hold(key, v); this.setNative(v, constAV(key)); continue; }
      const own = this.field(x, key);
      this.read(own);
      if (own.accessor) {
        this.callSetter(c, i, own, x, v);
        if (!own.maybe) continue;
      }
      this.lateSetter(x, key, x, v);
      if (x.loose) this.throws('TypeError');
      if (own.ro) { this.readOnly(x); if (x.realm && !own.redefined) continue; } // it can be written before that
      if (!own.exists || own.absent || own.put || own.accessor) {
        const sets = [], open = this.settersFor(x, key, sets);
        if (open === null) { this.loosen(x); this.escape(v, key); continue; }
        for (const f of sets) this.callSetter(c, i, f, x, v);
        if (sets.length > 1 && isTyped(x)) this.expose(x);
        if (sets.length) {
          if (!own.exists && !open) continue;
          // some instances have it from before there was a setter, or it isn't the setter's name
          this.lacks(own);
          if (isTyped(x)) this.expose(x);
        }
      }
      if (!own.exists) own.put = true;
      if (x.realm && !this.holds(x)) this.escape(v, key);
      if (x.realm && x.kind === 'native') for (const s of [ this.onNative(key), this.wildSlot('') ]) this.write(s, v);
      this.writeField(own, v);
      if (x.kind === 'array') {
        x.anyName = true;
        this.write(x.extra, v);
        if (key === 'constructor') { this.escape(v); this.loosen(x); }
      }
    }
  }
  // what the program puts on the global object is known until unknown code has that object
  holds(x) { return x === this.global && !x.leaked; }
  readOnly(x) {
    this.throws('TypeError');
    if (!x.realm) this.expose(x);
  }
  callSetter(c, i, f, x, v) {
    const s = this.read(f.setter);
    if (f.cls) this.lateSetter(f.cls, f.name, x, v);
    if (isBot(s) || s.f & U) this.throws('TypeError');
    if (isBot(s)) return;
    if (x.loose && known(x)) this.callBack(s, objOf(x, x.single), [ v ]); else this.invoke(c, i, s, objOf(x, x.single), [ v ]);
  }
  // p is in unknown hands. its getters, and those above it, get x: what they give. key: null for any
  handed(p, key, x, seen = new Set()) {
    let r = BOT;
    if (seen.has(p) || p.realm) return r;
    seen.add(p);
    if (!known(p) && this.mayAccess(key)) this.loosen(x);
    this.asking(p);
    if (key === null) { this.ownFields(p); if (this.now) (p.enumerated ??= new Set()).add(this.now); }
    for (const f of key === null ? [ ...p.fields.values() ] : [ this.field(p, key) ]) {
      this.read(f);
      if (!f.accessor || isPrivate(f.name)) continue;
      const g = this.read(f.getter);
      if (!isBot(g)) r = join(r, this.callBack(g, objOf(x, x.single), []));
    }
    if (key === null || this.wild(p, key)) r = join(r, this.gotAny(p, x));
    const list = this.protosOf(p);
    if (list === null) this.loosen(x); else for (const q of list) r = join(r, this.handed(q, key, x, seen));
    return r;
  }
  // p's under a name only known at runtime, also in place of what is there
  lateSetter(p, key, x, v) {
    if (!p.anyAccess || !this.wild(p, key)) return;
    const f = this.read(p.anyAccess.setter);
    if (!isBot(f)) this.callBack(f, objOf(x, x.single), [ v ]);
  }
  // whether what is stored can end up in the object itself, null when unknown. sets: the accessors that can take it, of: what is stored into
  settersFor(x, key, sets, seen = new Set(), of = x) {
    // a class can stand for several objects of one chain
    if (seen.has(x)) return false;
    seen.add(x);
    const list = this.protosOf(x);
    if (list === null) return null;
    let open = !list.length || !!x.protoSlot && (x.protoSlot.av.f & N) !== 0;
    const before = this.fixedSeen;
    for (const p of list) {
      const f = this.field(p, key), any = p.anyAccess && this.wild(p, key), n = sets.length;
      this.read(f);
      if (p.loose && !p.realm && !known(p) && (p.anyAccess || this.mayAccess(key))) return null;
      if (f.ro) this.fixedSeen++;
      if (f.accessor) sets.push(f);
      if (any) sets.push(p.anyAccess);
      if (f.accessor ? f.maybe : !f.exists || f.absent) {
        const up = this.settersFor(p, key, sets, seen, of);
        if (up === null) return null;
        open ||= up || f.exists && !(f.accessor && isBot(this.read(f))); // where there's a value
      } else if (!f.accessor) open = true;
      // as when it is read
      if (sets.length > n && p.loose && !p.realm && !of.realm && !this.stays(p, f, this.read(f))) this.expose(of);
    }
    if (this.fixedSeen !== before) this.readOnly(x);
    return open;
  }
  // unknown objects can have an accessor of this name, null for any, or get another prototype
  mayAccess(key) {
    if (this.now) { const l = this.accessUsers.get(key); if (l) l.add(this.now); else this.accessUsers.set(key, new Set([ this.now ])); }
    return this.accessNames === null || (key === null ? this.accessNames.size > 0 : this.accessNames.has(key));
  }
  accessOn(key) {
    if (this.accessNames === null || key !== null && this.accessNames.has(key)) return;
    if (key === null) this.accessNames = null; else this.accessNames.add(key);
    for (const l of key === null ? this.accessUsers.values() : [ this.accessUsers.get(key) ?? EMPTY, this.accessUsers.get(null) ?? EMPTY ]) for (const n of l) this.push(n);
  }
  // the prototype an unknown object gets
  accessFrom(v, seen = new Set()) {
    if (v.f & O) this.accessOn(null);
    for (const p of v.o) if (!seen.has(p)) {
      seen.add(p);
      p.lends = true;
      if (p.anyAccess) this.accessOn(null);
      for (const o of p.insts) for (const [ k, q ] of o.props) if (q.get || q.set) this.accessOn(k);
      for (const f of p.fields.values()) if (f.accessor) this.accessOn(f.name);
      this.accessFrom(p.protoSlot ? this.read(p.protoSlot) : p.proto ? objOf(p.proto) : UNDEF, seen);
    }
  }
  define(o, key, v, e) {
    if (isBot(v)) return;
    if (o.f & O) { this.escape(v, key); this.writeName(key, v); }
    for (const x of o.o) {
      if (x.kind === 'array' && key === 'length' || x.loose && !x.realm && !known(x)) { this.alters(x, key); this.loosen(x); this.escape(v, key); continue; }
      if (this.now && x.enumerated && !this.field(x, key).exists) for (const n of x.enumerated) this.push(n);
      if (x.loose) this.throws('TypeError'); else this.asking(x);
      const f = this.field(x, key);
      if (!f.exists) f.e = e; else if (e) this.shows(f);
      if (x.realm) this.escape(v, key);
      this.writeField(f, v, x.kind === 'object');
    }
  }
  method(o, { key, kind, e }, fn) {
    if (kind !== 'get' && kind !== 'set') return this.define(o, key, fn, e);
    if (o.f & O) { this.escape(fn); this.accessOn(key); if (kind === 'get') this.hold(key, OBJECT); }
    for (const x of o.o) {
      const f = this.field(x, key);
      if (x.leaked) this.alters(x, key);
      this.accessor(f);
      if (!f.exists) { this.there(f); f.e = e; for (const r of f.readers) this.push(r); } else if (e) this.shows(f);
      const half = kind === 'get' ? 1 : 2;
      if (!(f.coded & half)) { f.coded |= half; for (const r of f.readers) this.push(r); }
      this.write(kind === 'get' ? f.getter : f.setter, fn);
    }
  }
  // what a definition leaves out stays as it was, and that can be nothing
  halves(f, get, set) {
    this.read(f);
    f.lacks |= (get ? 0 : 1) | (set ? 0 : 2);
    const lacks = f.lacks | (f.coded && f.coded ^ 3);
    for (const [ half, s, by ] of [ [ 1, f.getter, get ], [ 2, f.setter, set ] ]) {
      if (lacks & half && (by || !isBot(this.read(s)))) this.write(s, UNDEF);
      if (by) this.write(s, by);
    }
  }
  // [ this, function ] for each kind of receiver
  gotten(x, key, seen = new Set()) {
    if (seen.has(x)) return false;
    seen.add(x);
    const f = this.field(x, key);
    return f.accessor || !(f.exists && !f.absent) && (this.protosOf(x) ?? EMPTY).some(p => this.gotten(p, key, seen));
  }
  methods(c, o, key, i = null) {
    const out = [];
    if (o.f & NIL) this.throws('TypeError');
    if (o.f & S) out.push([ V.withFlags(o, S, []), this.lookup(this.clsOf(this.realm.StringPrototype), key) ]);
    if (o.f & NUM) out.push([ V.withFlags(o, NUM | NZ, []), this.lookup(this.clsOf(this.realm.NumberPrototype), key) ]);
    if (o.f & BOOL) out.push([ V.withFlags(o, BOOL, []), this.lookup(this.clsOf(this.realm.BooleanPrototype), key) ]);
    if (o.f & BIG) out.push([ V.BIGINT, this.lookup(this.clsOf(this.realm.BigIntPrototype), key) ]);
    if (o.f & SYM) out.push([ V.SYMBOL, this.lookup(this.clsOf(this.realm.SymbolPrototype), key) ]);
    let recv = BOT, f = BOT;
    for (const x of o.o) {
      let m = x.gives && key === 'next' ? ANY : this.lookup(x, key, i && c, i);
      if (x.loose && known(x) && !(m.f & O) && this.gotten(x, key)) m = join(m, OBJECT);
      if (x.loose && known(x)) { recv = join(recv, objOf(x, o.inst)); f = join(f, m); } else out.push([ objOf(x, o.inst), m ]);
    }
    if (recv.o.length) out.push([ recv, f ]);
    return out;
  }

  // more than one function for a kind of value is left to general code
  mixedMethods(list) {
    list = list.filter(([ v ]) => !v.o.length || !isTyped(v.o[0]));
    if (list.length === 1 && list[0][0].o.length && known(list[0][0].o[0]) && !(list[0][1].f & O) && list[0][1].o.every(x => x.kind === 'func')) return false;
    if (list.some(([ , f ]) => !isBot(f) && !V.constOf(f) && (!V.isStatic(f) || f.o.length !== 1 || f.o[0].native === '*'))) return true;
    return list.some(([ v ]) => v.o.length || v.f & (BIG | SYM)) && list.some(([ , f ]) => f.o[0] !== list[0][1].o[0]);
  }

  keyOf(c, i, k) {
    if (k.f & O) this.unknown();
    let r = k.f & O ? new AV(k.f & ~O | S | SYM, k.lo, k.hi) : V.withFlags(k, -1, []);
    if (!k.o.length) return r;
    for (const o of k.o) r = join(r, this.toPrim(c, i, o, 'string'));
    return r;
  }
  getElem(c, i, o, k, sure = false, own = false) {
    if (isBot(k) || isBot(o)) return BOT;
    // turned into text again it can be another, and a setter all objects have can have taken it
    if (own && (k.f & O || k.o.length || this.sharedAccess())) own = false;
    k = this.keyOf(c, i, k);
    if (isBot(k)) return BOT;
    this.anySymbol(o, k);
    if (!constOf(k)) for (const x of o.o) if (x.kind !== 'array') this.anyKey(x);
    let r = BOT;
    if (o.f & O) {
      for (const s of this.keyStrings(k) ?? EMPTY) this.readsGiver(s);
      this.escape(k); this.unknown(); r = this.anything();
    }
    if (this.given.size && (k.f & (S | O) || k.o.length) && (o.f & (O | S) || o.o.some(x => !isTyped(x)))) {
      const names = this.keyStrings(k), from = this.holders(o);
      if (!names) r = join(r, this.askedFrom(c, from)); else for (const s of names) r = join(r, this.givenAs(s, from ?? this.elsewhere));
    }
    if (o.f & NIL) this.throws('TypeError');
    const numeric = k.f & (NUM | U), other = k.f & (O | SYM | BIG) || k.o.length, named = k.f & ~(NUM | NZ) || k.o.length;
    if (o.f & ARGS) {
      if (k.f & ~(I | D | NAN | NZ) || k.o.length) return ANY;
      c.args.forEach((s, n) => { if (n < c.argc && n >= k.lo && n <= k.hi) r = join(r, this.read(s)); });
      if (k.f & (D | NAN) || k.lo < 0 || k.hi >= c.argc) r = join(r, UNDEF);
    }
    if (o.f & S) {
      r = join(r, join(numeric || k.f & S || other ? STRING : BOT, UNDEF));
      if (named & ~U) r = join(r, LENGTH);
    }
    if (o.f & (NUM | BOOL | BIG | SYM)) r = join(r, UNDEF);
    if (named & ~U) for (const p of this.primitiveProto(o.f)) r = join(r, this.anyProp(p, k));
    for (const x of o.o) {
      if (x.kind === 'array') {
        const own = numeric ? this.nth(x, k) : null;
        if (own) r = join(r, own); else if (numeric) {
          const v = this.read(x.elem);
          r = join(r, v);
          if (!(sure && !x.loose) && (v.f & U || !this.inside(x, k))) r = join(r, this.gapOf());
        }
        if (named) r = join(r, join(this.read(x.extra), UNDEF));
        if (other || k.f & S && !(k.s && k.s.every(s => !/^\d/.test(s)))) { this.escape(k); r = join(r, this.anyProp(x, k)); }
          else if (k.f & S) for (const s of k.s) r = join(r, this.lookup(x, s, c, i));
        continue;
      }
      if (x.kind === 'host' && x.type in V.ELEMENTS && !(k.f & ~(NUM | NZ | U)) && !k.o.length) { r = join(r, join(V.ELEMENTS[x.type].av, UNDEF)); continue; }
      if (x.loose && !x.realm && !known(x)) { this.escape(k); this.unknown(); r = join(r, ANY); continue; }
      const numbered = this.indexes(x, k), names = numbered === null && this.keyStrings(k);
      if (names === null) { this.escape(k); r = join(r, this.anyProp(x, k, own)); continue; }
      // beside names made at run time, general code finds a getter
      if (isTyped(x) && this.namesOf(x, k) === null && [ ...numbered ?? EMPTY, ...this.keyStrings(V.without(k, NUM | NZ)) ?? EMPTY, ...names || EMPTY ].some(s => this.gotten(x, s))) this.expose(x);
      if (numbered) {
        r = join(r, UNDEF);
        for (const n of numbered) r = join(r, this.lookup(x, n, c, i));
        this.upward(x, p => { if (p.extra) r = join(r, this.read(p.extra)); r = join(r, this.gotAny(p, x)); });
        if (!(named & ~U)) {
          let found = false;
          if (named) this.upward(x, p => { if (!p.realm) { const f = this.field(p, 'undefined'); this.read(f); found ||= f.exists; } });
          if (found) r = join(r, this.lookup(x, 'undefined', c, i));
          continue;
        }
      }
      const more = names || this.keyStrings(V.without(k, NUM | NZ));
      if (more === null) { this.escape(k); r = join(r, this.anyProp(x, k)); continue; }
      for (const s of more) {
        r = join(r, this.lookup(x, s, c, i));
        if (this.it.late.has(s)) r = join(r, this.avOf(this.it.late.get(s)));
      }
    }
    return r;
  }
  // an unknown symbol can name any symbol property
  anySymbol(o, k) {
    if (k.f & (SYM | O)) for (const x of o.o) this.upward(x, p => {
      if (p.realm || p.symbolRead) return;
      p.symbolRead = true;
      if (p.symbols) this.expose(p);
    });
  }
  // storing where a compile-time list had an element can leave a gap once it was shorter in between
  resizes(x) {
    if (x.resized) return;
    x.resized = true;
    for (const n of x.within ?? EMPTY) this.push(n);
  }
  // whether every such list has an element there
  inside(x, k) {
    if (!V.inside(x, k)) return false;
    if (this.now) { this.asking(x); (x.within ??= new Set()).add(this.now); }
    return true;
  }
  // whether every object has an accessor beside __proto__, with which only objects come back as they were stored
  sharedAccess() {
    const p = this.clsOf(this.realm.ObjectPrototype);
    this.asking(p);
    return !!p.anyAccess || [ ...p.single.props ].some(([ k, q ]) => k !== '__proto__' && (q.get || q.set)) || [ ...p.fields.values() ].some(f => f.accessor && f.name !== '__proto__');
  }
  // nothing from p up can be handed the object that is read. new accessors of a class are left to the runtime, see nameless
  getterless(p) {
    for (; p && !p.realm; p = p.proto) {
      this.asking(p);
      if (p.accessors || p.anyAccess || p.protoSlot || !known(p) && !(Prefs.names && p.single?.protoOf && !p.moved)) return false;
    }
    return !this.sharedAccess();
  }
  // a function of the language nobody knows
  someNative() { return this.keyed('some native', () => { const c = this.newCls('native', this.clsOf(this.realm.FunctionPrototype), 'native'); c.native = '*'; c.realm = c.loose = true; return c; }); }
  // the constructors a name only made at runtime is taken not to be, of an object that inherits this field: by them everything a
  // program has would be reached. who reads one all the same gets a function in its place that refuses to be used
  passedOver(f) { return f.name !== 'constructor' || !f.exists || f.e || f.accessor ? EMPTY : f.av.o.filter(x => x.kind === 'func' && x.single && known(x)); }
  refused() { return this.keyed('refused', () => { const c = this.newCls('native', this.clsOf(this.realm.FunctionPrototype), 'native'); c.native = '*'; c.realm = c.loose = c.refused = true; return c; }); }
  standFor(y) {
    if (this.now) this.asking(y);
    if (this.stoodFor.has(y)) return;
    this.stoodFor.add(y);
    for (const n of this.sought) this.push(n);
  }
  // whether a key is a text only known at runtime and none of the program's own can be it
  madeName(k) {
    if (!Prefs.names || !(k.f & O) && !k.o.length && !(k.f & S && !k.s)) return false;
    if (this.now && !this.frozen) { const l = this.methodUsers.get('constructor'); if (l) l.add(this.now); else this.methodUsers.set('constructor', new Set([ this.now ])); }
    return !this.lost.has('constructor');
  }
  // those a read passes over
  overs(o, k) {
    const out = new Set();
    if (this.madeName(k)) for (const x of o.o) if (known(x) && !x.realm) this.upward(x, p => { const f = p === x || p.realm ? null : p.fields.get('constructor'); if (f) for (const y of this.passedOver(f)) out.add(y); });
    return [ ...out ];
  }
  // the classes one of these can be where the other can be what stands for them
  standing(a, b) {
    if (!this.stoodFor.size || !(a instanceof AV) || !(b instanceof AV)) return EMPTY;
    const out = new Set(), one = (x, y) => { if (y.f & O || y.o.some(z => z.refused)) for (const z of x.o) if (this.stoodFor.has(z) && known(z)) out.add(z); };
    one(a, b);
    one(b, a);
    return out.size ? [ ...out ] : EMPTY;
  }
  // v with those left out
  passing(v, over) {
    if (!over.length) return v;
    for (const y of over) this.standFor(y);
    return join(V.withFlags(v, -1, v.o.filter(y => !over.includes(y))), objOf(this.refused()));
  }
  // what is used of a value, which a refused function isn't
  willing(v) {
    if (!v.o.some(x => x.refused)) return v;
    this.throws('TypeError');
    return V.withFlags(v, -1, v.o.filter(x => !x.refused));
  }
  // looked for in a list by the library, which can't tell a class from what stands for it
  itself(v) {
    if (!Prefs.names) return;
    if (this.now) this.sought.add(this.now);
    for (const x of v.o) if (this.stoodFor.has(x)) this.loosen(x);
  }
  // what one of the language's own objects, met at or above x, has under a name nobody knows
  anyOfLanguage(p, x, numbered) {
    let r = numbered ? BOT : objOf(this.someNative());
    if (!numbered && p === x) for (const { v } of p.single?.props.values() ?? []) if (!(v instanceof HObj)) r = join(r, constAV(v)); else if (!v.native) r = join(r, OBJECT);
    if (!p.added) {
      p.added = new Slot(p.name + '[*]');
      for (const f of p.fields.values()) if (f.runtime) p.added.av = join(p.added.av, f.av);
    }
    r = join(r, this.read(p.added));
    if (p.leaked || p === this.global) r = join(r, this.read(this.nameSlot('*')));
    // what this one got that way, functions of the language stand for each other
    if (p.anyName || p.kind === 'native' || p === x) r = join(r, this.wildAt(null));
    if (!numbered && !this.wildOn.has(p)) this.seeWild(p);
    return r;
  }
  // own: it surely has it itself
  anyProp(x, k, own = false) {
    // what is unknown can be anything but what is still known, so that has to be there beside it
    let r = own ? BOT : UNDEF, lost = false;
    const numbered = k !== null && (k.f & S) !== 0 && V.numberedKey(k), made = k !== null && this.madeName(k);
    const seen = new Set(), visit = p => {
      if (seen.has(p)) return;
      seen.add(p);
      if (this.now) (p.enumerated ??= new Set()).add(this.now);
      if (p.realm) {
        r = join(r, this.anyOfLanguage(p, x, numbered));
      } else if (p.loose && !known(p)) {
        if (isTyped(x) && !this.getterless(p)) this.expose(x);
        r = join(r, join(this.anything(), this.handed(p, null, x)));
        lost = true;
        return;
      }
      if (p.kind === 'array') r = join(r, join(join(this.read(p.elem), this.read(p.extra)), numbered ? BOT : this.read(this.lengths)));
        else if (p.extra) r = join(r, this.read(p.extra));
      if (p.kind === 'func' && !numbered) r = join(r, join(STRING, LENGTH));
      if (!p.realm) {
        this.ownFields(p);
        r = join(r, this.gotAny(p, x));
        for (const f of p.fields.values()) if (f.exists && (!numbered || NUMBERED_NAME.test(f.name))) {
          r = join(r, this.passing(this.read(f), made && p !== x ? this.passedOver(f) : EMPTY));
          if (!f.accessor || isPrivate(f.name)) continue;
          const g = this.read(f.getter);
          if (isTyped(x)) this.expose(x);
          r = join(r, isBot(g) ? UNDEF : this.callBack(g, objOf(x, x.single), []));
        }
      }
      const list = own ? EMPTY : this.protosOf(p);
      if (list === null) { r = join(r, ANY); lost = true; } else for (const q of list) visit(q);
    };
    visit(x);
    if (lost) this.unknown();
    return r;
  }
  // what accessors under names only known at runtime give, those p has when x is asked
  gotAny(p, x = p) {
    if (!p.anyAccess) return BOT;
    if (isTyped(x)) this.expose(x);
    const g = this.read(p.anyAccess.getter);
    this.unknown();
    return isBot(g) ? UNDEF : this.callBack(g, objOf(x, x.single), []);
  }
  // numbered properties a key can be, null for other keys
  indexes(x, k) {
    if (!(k.f & NUM) || constOf(V.withFlags(k, NUM | NZ, []))) return null;
    const out = new Set();
    for (let p = x; p; p = p.proto) {
      if (p.protoSlot) return null;
      if (p.instsSeen !== p.insts.length) {
        p.instsSeen = p.insts.length;
        p.instNames = [];
        for (const o of p.insts) for (const n of o.props.keys()) if (isNumberName(n)) p.instNames.push(n);
      }
      for (const n of p.instNames) out.add(n);
      if (p.digits) for (const f of p.digits) if (f.exists) out.add(f.name);
      if (this.now) (p.numbered ??= new Set()).add(this.now);
    }
    return [ ...out ];
  }
  // past what there is room for, left to the runtime
  stretch(x, k) {
    if (!(k.f & NUM) || k.lo <= V.MAX_LENGTH) return;
    this.loosen(x);
    this.long(k);
  }
  long(k) { if (k.f & NUM && k.lo > V.MAX_LENGTH && k.hi < 2 ** 32) this.write(this.lengths, V.int(0, 2 ** 32 - 1)); }
  inExtra(x, key) {
    return x.kind === 'array' && known(x) && !this.field(x, key).exists && !isBot(this.read(x.extra)) && (x.anyText || /^(true|false|null|undefined|NaN|-|Infinity)/.test(key)) &&
      !isSymbolName(key) && ![ this.realm.ArrayPrototype, this.realm.ObjectPrototype ].some(x => x.props.has(key));
  }
  // null for any
  named(x) { return isTyped(x) && (x.kind === 'array' || !x.protoSlot && (x.kind === 'object' && x.ctor === true || x.kind === 'func')); }
  wild(x, key) { return x.extra !== null && x.kind !== 'array' && !(x.kind === 'func' && key === 'prototype') && (x.anyName || (x.endName ? NUMBERED_NAME : NUMBER_NAME).test(key)); }
  anyAccessor(x, get, set) {
    this.expose(x);
    if (x.lends) this.accessOn(null);
    if (!x.anyAccess) {
      x.anyAccess = { getter: new Slot(x.name + '[get ?]'), setter: new Slot(x.name + '[set ?]') };
      for (const l of [ x.askers, x.enumerated ]) for (const n of l ?? EMPTY) this.push(n);
      for (const f of x.fields.values()) for (const n of f.readers) this.push(n);
      for (const s of [ x.anyAccess.getter, x.anyAccess.setter ]) { s.loose = s.keep = s.deep = true; s.leaked = x.leaked; }
    }
    this.setAny(x, UNDEF, STRING);
    this.write(x.anyAccess.getter, get);
    this.write(x.anyAccess.setter, set);
  }
  setAny(x, v, k) {
    if (x.loose) this.throws('TypeError'); else this.asking(x);
    if (x.kind === 'array') {
      if (!x.anyText) { x.anyText = true; for (const n of x.extra.readers) this.push(n); }
      this.write(x.elem, join(v, UNDEF)); this.write(x.extra, v);
      x.beyond = true;
      if (!V.numberedKey(k)) this.resizes(x); // can be its length
      return;
    }
    // the first version already handles the known names
    if (this.frozen && !x.extra) return;
    const named = !V.numberedKey(k), ends = named || (k.f & S) !== 0, sets = this.accessorsOf(x);
    if (sets === null || sets.some(([ p ]) => p.realm)) { this.loosen(x); this.escape(v); return; }
    for (const [ p, f ] of sets) {
      if (!named && f !== p.anyAccess && !(ends ? NUMBERED_NAME : NUMBER_NAME).test(f.name)) continue;
      this.expose(x);
      const g = this.read(f.setter);
      if (isBot(g)) this.throws('TypeError'); else this.callBack(g, objOf(x, x.single), [ v ]);
    }
    if (k.f & (SYM | O)) x.anySymbol = true;
    if (!x.extra || named && !x.anyName || ends && !x.endName) {
      if (!x.extra) {
        x.extra = new Slot(x.name + '[?]');
        x.extra.cls = x;
        for (const n of x.numbered ?? []) this.push(n);
      }
      x.anyName ||= named;
      x.endName ||= ends;
      if (x.enumerated) for (const n of x.enumerated) this.push(n);
      for (const f of x.fields.values()) for (const n of f.readers) this.push(n);
    }
    this.write(x.extra, v);
    // prototype of functions stays as it is
    for (const f of x.fields.values()) if (f.exists && this.wild(x, f.name)) this.write(f, v);
  }
  namesOf(x, k) {
    let extra = false;
    if (!constOf(k) && (!this.upward(x, p => { extra ||= p.extra !== null; }) || extra)) return null;
    const numbered = this.indexes(x, k), out = this.keyStrings(numbered === null ? k : V.without(k, NUM | NZ));
    return out && numbered ? [ ...numbered, ...out ] : out;
  }
  keyStrings(k) {
    if (k.f & (O | SYM | BIG) || k.o.length && !(k.f & NUM)) return null;
    const out = k.f & S && k.s ? k.s.slice() : [];
    if (k.f & S && !k.s) return null;
    if (k.f & NUM) {
      const v = constOf(V.withFlags(k, NUM | NZ, []));
      if (!v) return null;
      out.push(String(v.v));
    }
    if (k.f & U) out.push('undefined');
    if (k.f & N) out.push('null');
    if (k.f & T) out.push('true');
    if (k.f & F) out.push('false');
    return out;
  }
  // a function under a name that can be that of a method the language gives such objects
  overMethod(x, k, v) {
    const own = v.o.filter(y => y.kind === 'func' || y.kind === 'native'), names = this.keyStrings(k);
    if (!own.length || x.kind === 'object' || x.realm || names?.every(n => !this.finds(x, n))) return false;
    if (!x.puts) { x.puts = new Slot(x.name + '[own ?]'); for (const n of x.askers ?? EMPTY) this.push(n); }
    this.write(x.puts, V.withFlags(BOT, -1, own));
    return true;
  }
  copies(i) {
    if (i.op !== 'setelem') return false;
    const seen = new Set(), from = x => {
      if (seen.has(x)) return true;
      seen.add(x);
      return x.op === 'phi' ? this.follows(x.b, i.a[1]) && x.a.every(from) : x.op === 'refine' ? from(x.a[0]) : x.op === 'const' || x.op === 'getelem' && x.a[1] === i.a[1];
    };
    return from(i.a[2]);
  }
  // whether k is made on every way to b: what comes together there was read under this k, not under the one of the round before
  follows(b, k) {
    let r = FOLLOWS.get(k);
    if (!r) FOLLOWS.set(k, r = new Map());
    if (r.has(b)) return r.get(b);
    const seen = new Set([ b, k.b ]), work = b === k.b ? [] : [ b ];
    let all = b !== k.b;
    for (let x; all && (x = work.pop());) {
      all = x.id !== 0;
      for (const p of x.preds) if (!seen.has(p)) { seen.add(p); work.push(p); }
    }
    r.set(b, all);
    return all;
  }
  // to[k] = from[k]: where it is read when every way to the value uses the same key
  sameKey(c, i) {
    const k = i.a[1], from = [], ways = new Set();
    if (constOf(c.vals[k.id])) return null;
    const visit = x => {
      if (ways.has(x)) return true;
      ways.add(x);
      if (x.op === 'phi') return this.follows(x.b, k) && x.a.every((y, n) => !c.edges[x.b.first + n] || visit(y));
      if (x.op === 'refine') return visit(x.a[0]);
      if (x.op !== 'getelem' || x.a[1] !== k) return x.op === 'const';
      const o = c.vals[x.a[0].id];
      if (o.f & ~NIL || !o.o.every(y => known(y) && y.kind === 'object')) return false;
      from.push(...o.o);
      return true;
    };
    return visit(i.a[2]) && from.length ? { from, ways: [ ...ways ].reverse() } : null;
  }
  // what of v, read there, the checks on the way let through
  leftOf({ ways }, c, v) {
    const at = new Map(), of = x => at.get(x) ?? BOT;
    for (let more = true; more;) {
      more = false;
      for (const x of ways) {
        let n = x.op === 'getelem' ? v : x.op === 'const' ? c.vals[x.id] : BOT;
        if (x.op === 'phi') x.a.forEach((y, e) => { if (c.edges[x.b.first + e]) n = join(n, of(y)); });
        if (x.op === 'refine') {
          n = of(x.a[0]);
          // one that compares with something else can let all through
          if (x.a.length === 1 || x.a.length === 2 && x.a[1].op === 'const') n = V.refine(x.x, n, x.a.length > 1 ? c.vals[x.a[1].id] : null);
        }
        n = join(of(x), n);
        if (n !== of(x)) { at.set(x, n); more = true; }
      }
    }
    return of(ways.at(-1));
  }
  listedIn(c, k, from) {
    while (k.op === 'refine') k = k.a[0];
    if (k.op !== 'getelem' || k.a[0].op !== 'forinkeys') return false;
    const v = c.vals[k.a[0].a[0].id];
    return !(v.f & (O | S)) && v.o.every(x => from.includes(x));
  }
  // whether copyNames takes it that the name isn't the constructor plain objects have, in place of an own one
  passesConstructor(c, i) {
    const same = this.sameKey(c, i), o = c.vals[i.a[0].id], has = realm => x => { let r = false; this.upward(x, p => { r ||= p.realm === realm && this.field(p, 'constructor').exists; }); return r; };
    if (!same || !Prefs.names || this.keyStrings(c.vals[i.a[1].id]) || this.listedIn(c, i.a[1], same.from) || o.f & ~NIL || !o.o.every(x => known(x) && x.kind === 'object')) return false;
    return o.o.some(has(false)) && same.from.some(x => has(true)(x) && !has(false)(x));
  }
  copyNames(c, i, o, k, same) {
    const { from } = same, to = o.o, list = this.keyStrings(k), listed = list !== null || this.listedIn(c, i.a[1], from);
    if (o.f & ~NIL || !to.every(x => known(x) && x.kind === 'object') || !listed && !Prefs.names) return this.setElem(c, i, o, k, c.vals[i.a[2].id]);
    const names = new Set(list ?? []), above = [];
    let more = BOT;
    for (const x of from) {
      const all = this.upward(x, p => {
        if (!p.realm) {
          (p.enumerated ??= new Set()).add(this.now);
          this.ownFields(p);
          if (p.extra) more = join(more, this.read(p.extra));
        } else above.push(p);
        // for...in gives only the enumerable ones of what is inherited
        if (!list) for (const f of p.fields.values()) if (f.exists && !isPrivate(f.name) && !isSymbolName(f.name) && (p === x || f.e || !listed && !p.realm)) names.add(f.name);
      });
      if (!all) { this.unknown(); more = join(more, ANY); }
    }
    if (!listed && !V.numberedKey(k)) for (const p of new Set(above)) more = join(more, this.anyOfLanguage(p, null, false));
    // a method of the language then comes before one of the program
    if (!listed) for (const x of to) this.upward(x, p => {
      if (p.realm) return;
      (p.enumerated ??= new Set()).add(this.now);
      for (const f of p.fields.values()) if (f.exists && f.name !== 'constructor' && !isPrivate(f.name) && !isSymbolName(f.name) && above.some(q => this.field(q, f.name).exists)) names.add(f.name);
    });
    for (const x of [ ...to, ...from ]) this.anyKey(x);
    if (!list) for (const x of to) x.filled = true;
    for (const n of names) {
      let v = BOT;
      for (const x of from) v = join(v, n === 'constructor' && !listed ? this.passing(this.lookup(x, n, c, i), this.overs(objOf(x), k)) : this.lookup(x, n, c, i));
      v = this.leftOf(same, c, v);
      for (const x of to) this.setProp(c, i, objOf(x), n, v);
    }
    if (!list && !(isBot(more) && this.listedIn(c, i.a[1], from))) this.setElem(c, i, o, k, this.leftOf(same, c, join(more, UNDEF)));
  }
  setElem(c, i, o, k, v) {
    if (isBot(k) || isBot(v)) return;
    if (!this.copies(i)) this.renamed(k, v);
    k = this.keyOf(c, i, k);
    if (isBot(k)) return;
    this.anySymbol(o, k);
    if (!constOf(k)) for (const x of o.o) if (x.kind !== 'array') this.anyKey(x);
    if (o.f & NIL) this.throws('TypeError');
    // no call names a number, but some a text that ends in one
    if (!this.keyStrings(k) && this.copies(i) && (!V.numberedKey(k) || k.f & S)) this.hold(V.numberedKey(k) ? '#' : '*', v);
    if (o.f & O) {
      this.escape(k); this.escape(v); this.unknown();
      if (k.f === S && k.s) for (const s of k.s) this.writeName(s, v);
      if (!V.numberedKey(k)) this.long(v);
    }
    if (o.f & (S | NUM | BOOL | BIG | SYM)) this.throws('TypeError');
    for (const x of o.o) {
      if (x.kind === 'array') {
        this.stretch(x, k);
        const here = this.inside(x, k);
        if (!here) x.beyond = true;
        if (k.f & ~(NUM | NZ | NIL | BOOL) || k.o.length) {
          if (this.overMethod(x, k, v)) { this.loosen(x); this.escape(k); this.escape(v); continue; }
          this.stretch(x, v);
          if (x.leaked) this.escape(k);
          this.setAny(x, v, k);
          x.stored = true;
          continue;
        }
        if (k.f & ~(I | NZ) || k.lo < 0 || k.hi >= 2 ** 32 - 1) this.write(x.extra, v);
        if (!(k.f & NUM)) continue;
        this.write(x.elem, v);
        if (i.x !== 'sure' && !here) this.write(x.elem, UNDEF);
        x.stored = true;
        continue;
      }
      if (x.kind === 'host' && x.type in V.ELEMENTS && !(k.f & ~(NUM | NZ | U)) && !k.o.length && !(v.f & (O | BIG | SYM))) { if (v.o.length) converts(this, v); continue; }
      const names = x.loose && !x.realm && !known(x) ? null : this.keyStrings(k);
      if (names === null) {
        if (this.named(x) || x.loose && known(x)) { this.setAny(x, v, k); continue; }
        if (known(x)) { this.expose(x); this.setAny(x, v, k); continue; }
        if (x.realm && x !== this.global) this.nameAny(x, v, k);
        if (x.realm && x.kind === 'native') { this.escape(k); this.setNative(v, k); continue; }
        this.alters(x, null);
        this.overMethod(x, k, v);
        this.loosen(x); this.escape(k); this.escape(v);
        continue;
      }
      for (const s of names) this.setProp(c, i, objOf(x), s, v);
    }
  }

  nameAny(x, v, k = STRING) {
    if (!x.anyName) { x.anyName = true; for (const n of [ ...x.askers ?? [], ...x.enumerated ?? [] ]) this.push(n); }
    this.giveWild(k, v);
    if (x.kind === 'native' && x.native !== '*') this.write(this.onNative(null), v);
    this.seeWild(x);
  }
  setNative(v, k) {
    // functions there can be called, other objects just come back
    for (const y of v.o) if (y.kind === 'func') this.loosen(y);
    this.giveWild(k, v);
    this.seeWild();
  }

  awaited(o) {
    if (o.value && !this.ownThen(o)) return this.settle(this.read(o.value));
    if (o.leaked && !o.realm && (o.kind === 'object' || o.kind === 'host')) { this.unknown(); return ANY; }
    const t = this.lookup(o, 'then');
    if (t.f === U && !t.o.length) return objOf(o, o.single);
    this.loosen(o);
    this.unknown();
    return ANY;
  }
  // then is called with functions of the language, whatever it does. the language's own can be wrapped
  ownThen(o) {
    const f = this.field(o, 'then'), t = this.lookup(o, 'then');
    this.read(f);
    return f.exists || t.f !== 0 || t.o.length !== 1 || t.o[0].native !== 'Promise.prototype.then';
  }
  settle(v) {
    let r = v.f & O ? ANY : V.withFlags(v, -1, []);
    for (const o of v.o) r = join(r, o.value && !this.ownThen(o) ? this.settling?.has(o) ? BOT : this.settleOnce(o) : this.awaited(o));
    return r;
  }
  settleOnce(o) {
    this.settling ??= new Set();
    this.settling.add(o);
    const r = this.settle(this.read(o.value));
    this.settling.delete(o);
    return r;
  }

  // c, i: where it is iterated, objects with a layout are asked for their iterator there
  iterated(v, at, c = null, i = null) {
    let r = BOT;
    if (at !== undefined && !(v.f & ~NIL) && v.o.length && v.o.every(x => x.at && !this.goneOver(x))) {
      if (v.f) this.throws('TypeError');
      return v.o.reduce((r, x) => join(r, this.nth(x, constAV(at))), BOT);
    }
    if (v.f & O) { this.unknown(); r = ANY; }
    if (v.f & S) r = join(r, STRING);
    if (v.f & ~(S | O)) this.throws('TypeError');
    for (const o of v.o) {
      if ((o.kind === 'array' || o.kind === 'host' && (o.type === 'Map' || o.type === 'Set')) && this.goneOver(o)) { this.loosen(o); this.unknown(); r = join(r, ANY); }
        else if (o.kind === 'array') r = join(r, this.read(o.elem));
        else if (o.kind === 'host' && o.type === 'Set' && !o.loose) { this.asking(o); r = join(r, this.read(o.held)); }
        else if (o.kind === 'host' && o.type === 'Map' && !o.loose) { this.asking(o); r = join(r, pairs(this, o.pairsAt ??= { _site: undefined }, this.read(o.held), this.read(o.kept))); }
        else if (o.gives && !o.leaked) { this.asking(o); this.unknown(); r = join(r, this.read(o.gives)); }
        else if (known(o) && !this.has(o, this.ITERATOR) && !this.finds(o, this.ITERATOR)) { if (c) this.asking(o); else this.expose(o); this.throws('TypeError'); }
        else {
          const own = this.generatedBy(o, c, i);
          if (own) r = join(r, own); else { this.loosen(o); this.unknown(); r = join(r, ANY); }
        }
    }
    return r;
  }
  // what an object's own generator gives, null when that isn't known
  generatedBy(o, c = null, i = null) {
    if (o.kind !== 'object' || !known(o)) return null;
    const f = this.lookup(o, this.ITERATOR);
    if (f.f || !f.o.length || !f.o.every(x => x.kind === 'func' && x.fn.generator && !x.fn.async)) return null;
    this.asking(o);
    const there = c && isTyped(o) && f.o.length === 1;
    if (!there) this.expose(o);
    this.unknown();
    const all = there ? this.invoke(c, i, f, objOf(o, o.single), []) : this.callBack(f, objOf(o, o.single), []);
    return all.f || !all.o.every(x => x.gives && !x.leaked) ? null : all.o.reduce((r, x) => { this.asking(x); return join(r, this.read(x.gives)); }, BOT);
  }
  // whether what is walked here, an array, a Map or a Set, brings an iterator of its own
  goneOver(o) {
    const all = this.field(this.clsOf(this.realm[o.kind === 'array' ? 'ArrayPrototype' : o.type + 'Prototype']), this.ITERATOR);
    this.read(all);
    if (!this.has(o, this.ITERATOR) && !all.exists && !this.noIterator) return false;
    this.ownIterators = true;
    this.escape(all.av);
    return true;
  }
  asking(o) { if (this.now && !this.frozen) (o.askers ??= new Set()).add(this.now); }
  helper(c, i, v) {
    const { name } = i.x;
    if (v.some(x => x instanceof AV && isBot(x))) return BOT;
    switch (name) {
      case 'getiter': case 'asynciter': {
        const cls = this.keyed(`iter ${i.id} ${c.id}`, () => {
          const x = this.newCls('iter', null, 'iter');
          x.over = new Slot('over');
          x.owner = c;
          return x;
        });
        if (name === 'asynciter') { this.escape(v[0]); this.write(cls.over, OBJECT); } else { this.write(cls.over, v[0]); this.iterated(v[0], undefined, c, i); }
        return objOf(cls);
      }
      case 'iterstep': this.iterated(this.read(v[0].o[0].over), undefined, c, i); return BOOLEAN;
      case 'itervalue': return this.iterated(this.read(v[0].o[0].over), undefined, c, i);
      case 'iternext': return join(this.iterated(this.read(v[0].o[0].over), i.x.at, c, i), UNDEF);
      case 'iterrest': {
        const cls = this.arrayAt(this.nodeOf(i));
        this.write(cls.elem, this.iterated(this.read(v[0].o[0].over), undefined, c, i));
        return objOf(cls);
      }
      case 'iterclose': return;
      case 'asyncnext': case 'asyncclose': this.unknown(); return ANY;
      case 'asyncdone': return BOOLEAN;
      case 'objspread': {
        if (isBot(v[0]) || isBot(v[1])) return;
        const own = this.library(c, i, 'spread', UNDEF, v);
        if (own) { this.invoke(c, i, objOf(own), UNDEF, v); return; }
        const n = this.node(c, i);
        if (!n.general) { n.general = true; this.push(n); }
        for (const x of v) for (const o of x.o) if (known(o)) this.asking(o);
        if (!this.copyAll(v[0], v[1])) { this.escape(v[0]); this.escape(v[1]); this.unknown(); }
        return;
      }
      case 'setproto':
        if (this.reparent(v[0], v[1], true)) return;
        this.escape(v[0]); this.escape(v[1]); this.unknown(); return;
      case 'objrest': for (const x of v) this.escape(x); this.unknown(); return OBJECT;
      case 'intrinsic': if (i.x.callee.name === '__Porffor_module_namespace' && v[1].o.length === 1 && !v[1].f && known(v[1].o[0])) {
        // a namespace: names of exports, each with a getter
        const [ from ] = v[1].o, x = this.keyed(`namespace ${c.fn.id} ${i.id}`, () => this.newCls('object', null, 'namespace'));
        x.alloc = true;
        for (const o of from.insts) for (const k of o.props.keys()) this.field(from, k);
        (from.enumerated ??= new Set()).add(this.now);
        for (const f of [ ...from.fields.values() ]) if (f.accessor) this.writeField(this.field(x, f.name), this.callBack(this.read(f.getter), UNDEF, []), true);
        this.writeField(this.field(x, this.TAG), STRING, true);
        this.expose(x);
        this.expose(from);
        for (const y of v[0].o) this.expose(y);
        this.escape(v[2]);
        this.unknown();
        return objOf(x);
      }
      for (const x of v) this.escape(x); this.unknown(); return ANY;
      case 'tokey': {
        const k = constOf(v[0]);
        if (v[0].sym) return v[0];
        if (k) return constAV(String(k.v));
        if (v[0].f === S && !v[0].o.length) return v[0];
        if (v[0].o.length || v[0].f & O) { this.escape(v[0]); this.unknown(); }
        return v[0].f & (SYM | O) || v[0].o.length ? new AV(S | SYM) : STRING;
      }
      case 'defdata': {
        const { key, flags } = i.x;
        this.define(v[0], key, v[1], flags[0] === '1');
        for (const x of v[0].o) {
          const f = this.field(x, key);
          if (f.ro === (flags[1] === '0') && f.fixed === (flags[2] === '0') && f.definedBy) continue;
          f.definedBy ??= c.cls.definer;
          f.ro ||= flags[1] === '0';
          f.fixed ||= flags[2] === '0';
          for (const n of f.readers) this.push(n);
        }
        return;
      }
      case 'defelem': case 'defmethod': {
        const k = v[1].sym ? { v: symbolName(v[1].sym) } : constOf(v[1]);
        if (k && (name === 'defelem' || !/^\d/.test(k.v))) {
          if (name === 'defelem') this.define(v[0], String(k.v), v[2], true); else this.method(v[0], { key: k.v, kind: i.x.kind, e: !!i.x.e }, v[2]);
        } else if (name === 'defelem' && !v[0].f && v[0].o.every(known)) {
          if (v[1].f & O || v[1].o.length) { this.escape(v[1]); this.unknown(); }
          this.renamed(v[1], v[2]);
          this.hold('*', v[2]);
          for (const x of v[0].o) { this.expose(x); this.setAny(x, v[2], v[1]); }
        } else if (/^[gs]et$/.test(i.x.kind) && !v[0].f && v[0].o.every(known)) {
          // as with Object.defineProperty
          if (v[1].f & O || v[1].o.length) { this.escape(v[1]); this.unknown(); }
          this.renamed(v[1], ANY);
          const f = V.withFlags(v[2], 0);
          for (const x of v[0].o) if (i.x.kind === 'get') this.anyAccessor(x, f, BOT); else this.anyAccessor(x, BOT, f);
        } else {
          if (/^[gs]et$/.test(i.x.kind)) this.accessOn(null);
          for (const x of v[0].o) if (!x.anything) { x.anything = true; for (const n of this.implicit.readers) this.push(n); for (const n of x.askers ?? []) this.push(n); }
          for (const x of v) this.escape(x);
          this.hold('*', v[2]);
        }
        return;
      }
      case 'setname': return v[0];
      case 'push': for (const x of v[0].o) { x.grown = true; this.write(x.elem, v[1]); } return;
      case 'pushhole': for (const x of v[0].o) this.loosen(x); return; // elements written as missing stay missing
      case 'pushall': { const e = this.iterated(v[1], undefined, c, i); for (const x of v[0].o) { x.grown = true; this.write(x.elem, e); } return; }
      case 'restargs': {
        const cls = this.arrayAt(i.x.node);
        this.write(cls.elem, this.read(c.rest));
        return objOf(cls);
      }
      case 'coercible': if (v[0].f & NIL) this.throws('TypeError'); return;
      case 'given': return;
      case 'constwrite': case 'badassign': case 'badprivate': this.throws('TypeError'); return;
      case 'setglobal': {
        const g = this.clsOf(this.realm.global);
        this.escape(v[0], i.x.key);
        this.writeField(this.field(g, i.x.key), v[0]);
        if (i.x.strict) this.throws('ReferenceError');
        return;
      }
      case 'delglobal': this.loosen(this.clsOf(this.realm.global)); return BOOLEAN;
      case 'superget': {
        const [ home, self, k ] = v, s = constOf(k);
        let r = BOT;
        if (home.f || !s || self.f & O) {
          this.escape(self);
          this.escape(k);
          this.unknown();
          const up = (p, seen) => {
            for (const q of this.protosOf(p) ?? []) if (!seen.has(q)) {
              seen.add(q);
              for (const f of s ? [ this.field(q, String(s.v)) ] : q.fields.values()) if (f.accessor) this.escape(this.read(f.getter));
              up(q, seen);
            }
          };
          for (const h of home.o) up(h, new Set());
          if (!s) for (const h of home.o) if (known(h)) this.expose(h);
          return ANY;
        }
        for (const h of home.o) {
          const list = this.protosOf(h);
          if (list === null || h.leaked && !h.fn?.cls && !h.late) { this.escape(self); this.unknown(); r = join(r, ANY); continue; }
          for (const p of list) { this.asking(p); if (p.leaked && !p.realm && !this.field(p, String(s.v)).method) this.escape(self); for (const x of self.o) r = join(r, this.find(p, p, String(s.v), c, i, x)); }
        }
        return r;
      }
      case 'superset': {
        const k = constOf(v[2]);
        for (const x of v) this.escape(x);
        if (k) this.hold(String(k.v), v[3]); else this.renamed(v[2], v[3]);
        this.unknown();
        return;
      }
      case 'protoget': {
        let r = v[0].f ? OBJECT : BOT;
        for (const x of v[0].o) { this.asking(x); r = join(r, x.moved ? OBJECT : x.protoSlot ? this.read(x.protoSlot) : x.proto ? objOf(x.proto, x.proto.single) : NULL); }
        return r;
      }
      case 'thisonce': if (!(v[0].f & TDZ)) this.throws('ReferenceError'); return;
      case 'ctorret': {
        let r = v[0].f & ~O ? V.without(v[1], TDZ) : BOT;
        if (v[0].f & ~(U | O)) this.throws('TypeError');
        if (v[1].f & TDZ) this.throws('ReferenceError');
        for (const y of v[0].o) this.expose(y);
        return v[0].o.length || v[0].f & O ? join(r, V.withFlags(v[0], O)) : r;
      }
      case 'privatein': return BOOLEAN;
      case 'template': { const cls = this.arrayAt(i.x.node); this.write(cls.elem, STRING); this.loosen(cls); return objOf(cls); }
      case 'toobject': this.escape(v[0]); return OBJECT;
      case 'import': case 'importmeta': this.unknown(); return ANY;
      case 'rawout': {
        const raw = i.a[0], { quasis, expressions } = raw.x.quasi, b = expressions[i.x.n]._b;
        if (this.realm.numeric(b)) return V.NUMBER;
        let r = STRING;
        for (let n = 0; n < expressions.length; n++) {
          if (expressions[n]._b !== b) continue;
          const next = quasis[n + 1].value.raw;
          r = join(r, c.vals[raw.a[n].id]);
          if (/^\s*=[^=]/.test(next) ? !/^\s*=\s*(porf_(node_(str|cstr|utf16le)|bstr_of|ada_take)|pw_(str|info_log))\(/.test(next) : /^(\.\w+)?\s*([-+*/%|&^]|<<|>>)?=[^=]|^(\.\w+)?\s*(\+\+|--)/.test(next) || /(&|\+\+|--)\s*$/.test(quasis[n].value.raw)) r = ANY;
        }
        return r;
      }
      case 'unsupported': this.unknown(); return;
    }
    throw new Error('helper ' + name);
  }
  libraryOp(c, i) {
    switch (i.op) {
      case 'rawbin': case 'flag': return BOOLEAN;
      case 'rawdyn': {
        if (i.x !== '+') return BOOLEAN;
        const [ l, r ] = i.a.map(x => c.vals[x.id]), n = v => !v.o.length && !(v.f & ~(NUM | NZ));
        return isBot(l) || isBot(r) ? BOT : n(l) && n(r) ? V.NUMBER : PRIMITIVE;
      }
      case 'rawelem': case 'anyelem': return ANY;
      case 'libget': case 'libcall': return ANY;
      case 'intrinsic': return i.x.path === 'as' || i.x.path === 'get' || i.x.path === 'call' || /^coroutine/.test(i.x.path) || /^IR\.load(Un)?Jv$/.test(i.x.path) ? ANY : /^(fast|array\.has|hasLength|isPrototype|object\.maybe)/.test(i.x.path) ? BOOLEAN : UNDEF;
    }
  }
  nodeOf(i) { return i.node ??= { start: i.id }; }

  toPrim(c, i, o, hint) {
    if (o.loose && !o.realm) { this.unknown(); if (!o.leaked && quiet(this, o)) { converts(this, objOf(o)); return STRING; } this.loosen(o); return PRIMITIVE; }
    if (o.kind === 'native') return STRING;
    this.converted.add(o);
    if (this.has(o, this.TO_PRIMITIVE)) { this.loosen(o); this.unknown(); return PRIMITIVE; }
    const order = hint === 'string' ? [ 'toString', 'valueOf' ] : [ 'valueOf', 'toString' ];
    let r = BOT;
    for (const m of order) {
      const f = this.lookup(o, m, c, i);
      if (!f.f && f.o.length === 1 && f.o[0].native === 'Object.prototype.valueOf' || !(f.f & O) && !f.o.length) continue;
      if (!f.f) {
        let object = false;
        for (const x of f.o) {
          const v = this.invoke(c, i, objOf(x, x.single), objOf(o), []);
          if (v.o.length || v.f & O) object = true;
          r = join(r, v);
        }
        if (!object) return r;
      }
      this.loosen(o);
      this.unknown();
      return PRIMITIVE;
    }
    this.throws('TypeError');
    return r;
  }

  binary(op, a, b) {
    if (isBot(a) || isBot(b)) return BOT;
    if ((a.f | b.f) & (BIG | SYM | O) && !(op.length > 1 && op[1] === '=') && op !== '<' && op !== '>') {
      if ((a.f | b.f) & (SYM | O) || a.f & BIG || b.f & BIG) this.throws('TypeError');
      let r = a.f & (BIG | O) && b.f & (BIG | O) ? V.BIGINT : BOT;
      // usual for something that can be a string, the result is no name
      if (op === '+' && (a.f | b.f) & (S | O | ARGS)) r = join(r, V.concat(b));
      const p = V.withFlags(a, ~(BIG | SYM | S), []), q = V.withFlags(b, ~(BIG | SYM | S), []);
      if (op === '+' ? !isBot(p) && !isBot(q) : a.f & ~BIG && b.f & ~BIG) r = join(r, V.arith(op, V.toNumber(op === '+' ? p : a), V.toNumber(op === '+' ? q : b)));
      return r;
    }
    switch (op) {
      case '===': case '!==': case '==': case '!=': case '<': case '>': case '<=': case '>=': {
        if (op === '==' || op === '!=') for (const [ x, y ] of [ [ a, b ], [ b, a ] ]) if ((x.f & O || x.o.length) && y.f & (NUM | BOOL | S | BIG | SYM)) this.unknown();
        const r = V.compare(op, a, b);
        return r === null ? BOOLEAN : r ? V.TRUE : V.FALSE;
      }
      case '+': {
        if ((a.f | b.f) & (S | ARGS)) {
          let r = BOT;
          if (a.s && b.s && a.f === S && b.f === S && a.s.length * b.s.length <= 32) {
            const all = [];
            for (const x of a.s) for (const y of b.s) all.push(x + y);
            return V.strings(all);
          }
          const ka = constOf(a), kb = constOf(b);
          if (ka && kb) return constAV(ka.v + kb.v);
          r = V.concat(b);
          const na = V.withFlags(a, ~(S | ARGS), []), nb = V.withFlags(b, ~(S | ARGS), []);
          if (!isBot(na) && !isBot(nb)) r = join(r, V.arith('+', V.toNumber(na), V.toNumber(nb)));
          return r;
        }
      }
    }
    return V.arith(op, V.toNumber(a), V.toNumber(b));
  }

  // calls
  callsAny(f) {
    if (f.f & O) return true;
    for (const x of f.o) this.asking(x);
    // objects that are no functions are only refused
    const rest = f.o.filter(x => !isTyped(x) && !(known(x) && x.kind !== 'func'));
    return rest.length > 1 || rest.some(x => x.kind !== 'func' && x.kind !== 'native' || x.native === '*');
  }
  invoke(c, i, f, thisv, args, lits, newt = UNDEF) {
    if (args.some(isBot) || (isBot(thisv))) return BOT;
    f = this.willing(f);
    let r = BOT;
    const any = this.callsAny(f);
    if (any) {
      const list = f.o.filter(x => !isTyped(x) && !(known(x) && x.kind !== 'func'));
      if (list.length < f.o.length) this.throws('TypeError');
      if (!(f.f & O) && list.every(x => x.kind === 'func' || x.bound && !x.leaked)) r = this.callKnown(list.filter(x => !x.bound), thisv, args);
        else { this.escape(f); r = this.callUnknown([ thisv, ...args ]); }
    }
    if (f.f & ~O) this.throws('TypeError');
    for (const x of f.o) {
      if (x.kind === 'native') { r = join(r, this.native(c, i, x.native, thisv, args, false, lits)); continue; }
      if (x.bound && !x.leaked) { r = join(r, this.callBound(x, args)); continue; }
      if (x.kind === 'host') { r = join(r, this.callUnknown([ thisv, ...args ])); continue; }
      if (x.kind !== 'func') { this.throws('TypeError'); continue; }
      if (any && !isTyped(x)) continue;
      if (newt === UNDEF && x.fn.cls && (x.fn.kind === 'constructor' || x.fn.kind === 'derived')) { this.throws('TypeError'); continue; }
      const t = this.cloneFor(x, thisv, args.length, lits, false, args, this.noted(c, i));
      r = join(r, this.calledWith(t, thisv, args, newt, +(x.fn.rest ?? t.args.length)));
    }
    return r;
  }
  // seen: how many arguments it has by name
  calledWith(t, thisv, args, newt, seen) {
    const { rest } = t.fn, n = +(rest ?? t.args.length);
    this.write(t.thisv, this.givenThis(t, thisv));
    this.write(t.newt, newt);
    for (let k = 0; k < n; k++) this.write(t.args[k], args[k] ?? UNDEF);
    if (rest !== null) for (let k = n; k < args.length; k++) this.write(t.rest, args[k]);
    if (t.all) for (let k = seen; k < args.length; k++) this.escape(args[k]);
    return this.result(t);
  }
  givenThis(t, v) {
    if (t.sloppy && v.f & NIL) v = join(V.without(v, NIL), this.avOf(this.realm.global));
    return t.wraps && v.f & WRAPPED ? join(V.without(v, WRAPPED), OBJECT) : v;
  }
  callBack(f, thisv, args) {
    f = this.willing(f);
    if (f.f & O || f.o.some(x => x.kind !== 'func' && (x.kind !== 'native' || x.native === '*') && !(x.bound && !x.leaked))) { this.escape(f); return this.callUnknown([ thisv, ...args ]); }
    const own = f.o.filter(x => x.kind === 'func'), at = this.now;
    for (const x of own) this.expose(x);
    return f.o.reduce((r, x) => {
      if (x.kind === 'native') return join(r, at ? generalCall(this, at.c, at.i, x.native, thisv, taken(x.native, args), false) : ANY);
      return x.bound ? join(r, this.callBound(x, args)) : r;
    }, f.f & U ? join(UNDEF, this.callKnown(own, thisv, args)) : this.callKnown(own, thisv, args));
  }
  // whether what a value has of a class is what the caller gave
  isGiven(c, i, x, seen) {
    if (seen.has(i)) return true;
    seen.add(i);
    switch (i.op) {
      case 'this': case 'param': return true;
      case 'refine': case 'tdz': return this.isGiven(c, i.a[0], x, seen);
      case 'phi': return i.a.every(y => !holds(c, y, x) || this.isGiven(c, y, x, seen));
      case 'call': case 'callm': {
        const n = c.nodes[i.id], from = i.op === 'callm' ? 0 : 1;
        return !!n?.back && n.back.o.includes(x) && !n.fore.o.includes(x) && [ ...n.passed ].every(k => { const y = i.a[k === 'this' ? from : from + 1 + k]; return !y || !holds(c, y, x) || this.isGiven(c, y, x, seen); });
      }
    }
    return false;
  }
  // what a value had from the caller can come to it by another way too, which leaves it as it was
  checkGiven() {
    for (const c of new Set(this.clones.values())) {
      const had = c.generic ? c.same?.av : c.mine, own = c.generic ? c.ret.av : c.own;
      if (had?.o.length) for (const i of this.returnsOf(c))
        if (c.reach[i.b.id] && c.vals[i.a[0].id].o.some(x => !x.leaked && had.o.includes(x) && !own.o.includes(x) && !this.isGiven(c, i.a[0], x, new Set()))) this.push(this.node(c, i));
    }
  }
  returnsOf(c) { return c.rets ??= c.ssa.instrs.filter(x => x.op === 'ret'); }
  rootsOf(c, i, out, seen) {
    if (seen.has(i)) return;
    seen.add(i);
    switch (i.op) {
      case 'this': out.add('this'); break;
      case 'param': out.add(+i.x); break;
      case 'refine': case 'tdz': this.rootsOf(c, i.a[0], out, seen); break;
      case 'phi': for (const y of i.a) this.rootsOf(c, y, out, seen); break;
      case 'call': case 'callm': {
        const from = i.op === 'callm' ? 0 : 1;
        for (const k of c.nodes[i.id]?.passed ?? EMPTY) { const y = i.a[k === 'this' ? from : from + 1 + k]; if (y) this.rootsOf(c, y, out, seen); }
      }
    }
  }
  // notes what a call gave back
  gaveBack(c) {
    const n = this.now, back = join(n.back ?? BOT, this.back), fore = join(n.fore ?? BOT, this.fore), old = n.passed?.size ?? 0;
    n.passed ??= new Set();
    for (const x of this.passed) n.passed.add(x);
    if (back === n.back && fore === n.fore && n.passed.size === old) return;
    n.back = back;
    n.fore = fore;
    if (!isBot(back)) for (const x of this.returnsOf(c)) this.push(this.node(c, x));
  }
  callBound(x, args) {
    this.asking(x);
    // one that binds itself again calls the same
    if (x.calling) return BOT;
    x.calling = true;
    try {
      const r = this.callBack(this.read(x.bound.f), this.read(x.bound.self), [ ...x.bound.args.map(s => this.read(s)), ...args ]);
      this.fore = join(this.fore, V.withFlags(r, 0));
      return r;
    }
    finally { x.calling = false; }
  }
  methodOf(c, i, f, recv, args, key) {
    if (!this.frozen) for (const y of f.o) if (y.kind === 'func') (this.node(c, i).also ??= new Set()).add(y); else if (y.kind === 'native' || y.kind === 'host') this.node(c, i).others = true;
    if (f.f & O) return this.callNamed(key, args, recv, f);
    if (f.f || !f.o.length) this.throws('TypeError');
    let r = BOT;
    for (const y of f.o) {
      if (y.kind === 'object' || y.kind === 'array' || y.kind === 'regexp' || y.kind === 'error') { this.throws('TypeError'); continue; }
      // only what has this method gets here
      const on = recv.o.length > 1 ? V.withFlags(recv, y.kind === 'native' ? 0 : recv.f, recv.o.filter(x => (m => m.o.includes(y) || m.f & O)(this.lookup(x, key)))) : recv;
      r = join(r, y.kind === 'func' || y.bound && !y.leaked ? this.callBack(objOf(y), on, args) : y.kind === 'native' && y.native !== '*' ? this.foreign(generalCall(this, c, i, y.native, on, args, false)) : this.callUnknown([ on, objOf(y), ...args ]));
    }
    return r;
  }
  callKnown(list, thisv, args, newt = UNDEF) {
    let r = BOT;
    for (const x of list) {
      if (newt === UNDEF && x.fn.cls && (x.fn.kind === 'constructor' || x.fn.kind === 'derived')) { this.throws('TypeError'); continue; }
      const t = this.cloneFor(x, ANY, 0, null, true);
      this.awake(t);
      r = join(r, this.calledWith(t, thisv, args, newt, 0));
    }
    return r;
  }
  // the general version already takes everything the dropped ones were called with
  unite(fns) {
    for (const fn of fns) {
      const per = this.perFn.get(fn);
      for (const c of per.list) if (!c.generic) c.dropped = true;
      // the one past the most versions a function gets
      if (per.shared && this.modes.get(fn) === 'general') { per.shared.dropped = true; per.shared = null; }
      per.list = per.list.filter(c => c.generic);
    }
    const gone = [ ...new Set(this.clones.values()) ].filter(c => c.dropped);
    this.forget();
    this.alike();
    for (const c of gone) for (const n of c.callers) if (!n.c.dropped) this.push(n);
  }
  // general functions keep their general version, called or not
  sweep() {
    const live = new Set(), by = new Map(), all = [ ...new Set(this.clones.values()) ];
    for (const c of all) for (const n of c.callers) { let l = by.get(n.c); if (!l) by.set(n.c, l = []); l.push(c); }
    const work = all.filter(c => !c.dropped && (c === this.main || c.rooted || c.open || c.generic && c.cls.loose));
    while (work.length) {
      const c = work.pop();
      if (live.has(c) || c.dropped) continue;
      live.add(c);
      for (const x of by.get(c) ?? []) work.push(x);
    }
    for (const c of all) if (!live.has(c)) c.dropped = true;
    this.forget();
  }
  replace(change, some, changed = null) {
    for (const x of some.keys()) x.going = true;
    const has = av => { if (av instanceof AV) for (const x of av.o) if (x.going) return true; return false; };
    for (const x of slots) if (x.av.o.length && has(x.av)) { x.av = change(x.av); if (changed) for (const n of x.readers) if (!n.c.dropped) this.push(n); }
    for (const c of new Set(this.clones.values())) for (let k = 0; k < c.vals.length; k++) if (c.vals[k].o?.length && has(c.vals[k])) {
      c.vals[k] = change(c.vals[k]);
      if (changed) for (const u of c.ssa.instrs[k].uses) this.push(this.node(c, u));
    }
    for (const x of some.keys()) x.going = false;
  }
  // similar arrays and objects in one variable become one kind
  gather(list) {
    if (this.frozen) return;
    const by = new Map();
    for (const x of list) if (x.alloc && known(x) && !x.insts.length && !x.match && !x.protoSlot && !x.accessors && (x.kind === 'array' && (!isBot(x.elem.av) || list.length > URGENT) || x.kind === 'object' && x.keys !== undefined && !x.ctor && !x.late)) {
      const k = (x.loose ? '~' : '') + (x.kind === 'array' ? `${x.changed || !x.at ? '' : x.at.length} ${x.resized || x.grown ? '' : x.least} ${sortOf(x.elem.av)}` : `${x.proto?.id} ${x.keys.map(k => `${k}:${sortOf(x.fields.get(k)?.av ?? BOT)}`).join()}`), l = by.get(k);
      if (l) l.push(x); else by.set(k, [ x ]);
    }
    for (const l of by.values()) {
      if (l.length < 4 || l[0].met !== 0 && l.every(x => x.met === l[0].met)) continue;
      const id = ++this.grouped;
      for (const x of l) x.met = id;
      this.crowds.push(l);
    }
  }
  // whether merging leaves few enough
  room(list, most) {
    if (this.frozen || list.length > most * 4) return false;
    this.gather(list);
    let left = list.length;
    const ids = new Set();
    for (const x of list) if (x.met !== 0) { if (ids.has(x.met)) left--; else ids.add(x.met); }
    if (left > most) return false;
    this.mergeAt = 0;
    return true;
  }
  mergeSites() {
    const into = new Map(), root = x => { while (into.has(x)) x = into.get(x); return x; };
    // what made them isn't looked at again
    const wrote = (to, from) => { if (from.writers) { to.writers ??= new Set(); for (const w of from.writers) to.writers.add(w); } };
    // some can have become general, left our hands or gone since they were met
    const there = new Set(this.classes);
    for (const l of this.crowds.splice(0).map(l => l.filter(x => there.has(x)))) for (const m of [ l.filter(isTyped), l.filter(x => x.loose && known(x)), l.filter(x => !known(x)) ]) for (const x of m) {
      x.met = 0;
      if (!known(x)) continue;
      const p = root(m[0]), q = root(x);
      if (p !== q) into.set(q, p);
    }
    const same = new Map();
    for (const x of into.keys()) {
      const y = root(x);
      same.set(x, y);
      if (x.leaked) this.loosen(y); else if (x.loose) this.expose(y);
      if (x.opened) this.open(y);
      if (x.resized) y.resized = true;
      y.least = Math.max(0, Math.min(x.least, y.least));
      y.most = Math.max(x.most, y.most);
      if (x.beyond) y.beyond = true;
      for (const z of [ x, y ]) for (const n of z.within ?? EMPTY) this.push(n);
      if (x.grown) y.grown = true;
      if (x.rewritten) y.rewritten = true;
      if (x.stored) y.stored = true;
      if (x.strung) y.strung = true;
      if (x.anything) y.anything = true;
      if (x.anyKey) y.anyKey = true;
      if (x.listed) y.listed = true;
      for (const k of new Set([ ...x.fields.keys(), ...y.fields.keys() ])) {
        const f = this.field(x, k), g = this.field(y, k);
        if (f.accessor) { this.loosen(y); break; }
        if (f.exists !== g.exists || f.absent) this.lacks(g);
        if (f.exists) if (!g.exists) g.e = f.e; else if (f.e !== g.e) { g.e = true; this.lacks(g); }
        if (f.hid) g.hid = true;
        if (f.exists) { this.writeField(g, f.av, true); wrote(g, f); }
      }
      if (x.kind === 'array') {
        if (x.at && y.at && x.at.length === y.at.length) for (let n = 0; n < x.at.length; n++) { this.write(y.at[n], x.at[n].av); wrote(y.at[n], x.at[n]); }
          else { this.mix(x); this.mix(y); }
        this.write(y.elem, x.elem.av, true);
        wrote(y.elem, x.elem);
      }
      if (x.extra && !isBot(x.extra.av)) { this.write(y.extra ??= Object.assign(new Slot(y.name + '[?]'), { cls: y }), x.extra.av); wrote(y.extra, x.extra); }
    }
    if (!same.size) return;
    // met while they were merged
    this.crowds = this.crowds.map(l => [ ...new Set(l.map(x => same.get(x) ?? x)) ]);
    for (const [ k, x ] of this.byKey) if (same.has(x)) this.byKey.set(k, same.get(x));
    for (const c of new Set(this.clones.values())) {
      if (same.has(c.custom)) { c.dropped = true; for (const n of c.callers) if (!n.c.dropped) this.push(n); }
      for (const n of c.nodes) if (n?.makes?.some(x => same.has(x))) n.makes = n.makes.map(x => same.get(x) ?? x);
    }
    this.replace(av => av.o.reduce((r, x) => join(r, objOf(same.get(x) ?? x)), V.withFlags(av, -1, [])), same, true);
    this.classes = this.classes.filter(c => !same.has(c));
    for (const c of same.keys()) this.converted.delete(c);
    this.forget();
  }
  lacks(f) {
    if (f.absent) return;
    f.absent = true;
    for (const r of f.readers) this.push(r);
  }
  alike() {
    const first = new Map(), same = new Map();
    for (const c of this.classes) {
      if (c.kind !== 'func' || !c.alloc || !c.env || !c.fn) continue;
      const k = `${c.fn.id} ${this.rootEnv(c.env).id}`, x = first.get(k);
      if (!x) first.set(k, c); else if (!c.fields.size && !c.fn.constructs) same.set(c, x);
    }
    if (!same.size) return false;
    for (const [ c, x ] of same) {
      if (c.leaked) this.loosen(x); else if (c.loose) this.expose(x);
      this.byKey.set(c.key, x);
    }
    for (const c of new Set(this.clones.values())) if (same.has(c.cls) && !c.merged) c.dropped = true;
    this.replace(av => av.o.reduce((r, x) => join(r, objOf(same.get(x) ?? x)), V.withFlags(av, -1, [])), same, true);
    this.classes = this.classes.filter(c => !same.has(c));
    for (const c of same.keys()) this.converted.delete(c);
    this.forget();
    return true;
  }
  // who reads and writes what, once nothing changes
  forgetFlow() {
    for (const x of this.slots) { x.readers = NONE; x.writers = null; }
    this.slots = [];
    for (const c of this.clones.values()) for (const n of c.nodes) if (n) n.last = null;
  }
  // one word on the stack that looks like any of it would keep all of it
  release(again = false) {
    for (const c of this.clones.values()) {
      c.ssa = null;
      c.vals = [];
      c.nodes = [];
      c.args = [];
      c.callers.clear();
    }
    if (!again) for (const fn of this.ssas.keys()) CODE.delete(fn);
    this.ssas.clear();
    for (const c of this.classes) c.fields.clear();
    this.clones.clear();
    this.perFn.clear();
    this.byKey.clear();
    this.classes = [];
  }
  // forgets what only dropped versions make
  forget() {
    const envs = new Map(), lost = e => {
      e = this.rootEnv(e);
      let r = envs.get(e);
      if (r === undefined) envs.set(e, r = e.all.every(x => x.maker?.dropped));
      return r;
    };
    const dead = new Set(), gone = c => dead.has(c) || (c.owner ? c.owner instanceof Clone ? c.owner.dropped : dead.has(c.owner) : c.kind === 'func' && c.alloc && !!c.env && lost(c.env));
    for (let more = true; more;) {
      more = false;
      envs.clear();
      for (const c of this.classes) if (!dead.has(c) && !c.realm && gone(c)) { dead.add(c); more = true; }
      for (const c of new Set(this.clones.values())) if (!c.dropped && c.cls && dead.has(c.cls) && c.self.av.o.every(x => dead.has(x))) { c.dropped = true; more = true; }
    }
    for (const [ k, c ] of this.clones) if (c.dropped) { this.clones.delete(k); this.cloned -= c.ssa.instrs.length; }
    for (const per of this.perFn.values()) {
      per.list = per.list.filter(c => !c.dropped);
      if (per.shared?.dropped) per.shared = null;
      if (per.generic?.dropped) per.generic = null;
    }
    if (!dead.size) return;
    this.replace(av => V.withFlags(av, -1, av.o.filter(x => !dead.has(x))), dead);
    for (const [ k, c ] of this.byKey) if (dead.has(c)) this.byKey.delete(k);
    this.classes = this.classes.filter(c => !dead.has(c));
    for (const c of dead) this.converted.delete(c);
  }
  // the object a generator gives, `body` runs when something goes over it
  generated(t) {
    return this.keyed('host generator ' + t.id, () => {
      const p = this.newCls('host', null, 'Generator');
      p.type = 'Generator';
      p.alloc = true;
      p.gives = new Slot('yielded');
      p.body = t;
      return p;
    });
  }
  result(t) {
    const { fn } = t;
    if (fn.generator) return fn.async ? OBJECT : objOf(this.generated(t));
    if (!fn.async) {
      const r = this.read(t.ret), same = t.same === null ? BOT : this.read(t.same);
      this.back = join(this.back, t.generic ? same : t.mine);
      this.fore = join(this.fore, t.generic ? V.withFlags(r, 0) : givesBack(fn) ? t.own : V.withFlags(r, 0));
      if (t.passes.size) for (const x of t.passes) this.passed.add(x);
      return join(r, same);
    }
    const p = this.keyed('host promise ' + t.id, () => {
      const p = this.newCls('host', this.clsOf(this.realm.PromisePrototype), 'Promise');
      p.type = 'Promise';
      p.value = t.ret;
      p.alloc = true;
      p.owner = t;
      return p;
    });
    if (p.loose) this.looseSlot(t.ret, true);
    return objOf(p);
  }
  native(c, i, name, thisv, args, isNew, lits) {
    args = taken(name, args);
    if (/^(RegExp|JSON\.parse|BigInt|String\.prototype\.(match|matchAll|search))$/.test(name)) this.throws('SyntaxError');
      else if (/^(en|de)codeURI/.test(name)) this.throws('URIError');
    if (name === 'Function.prototype.call') {
      // what it gives back is one further on here
      const { passed } = this;
      this.passed = new Set();
      const r = this.invoke(c, i, thisv, args[0] ?? UNDEF, args.slice(1), lits?.slice(1));
      for (const k of this.passed) passed.add(k === 'this' ? 0 : k + 1);
      this.passed = passed;
      return r;
    }
    if (name === 'Function.prototype.apply') return this.foreign(this.appliedTo(c, i, thisv, args[0] ?? UNDEF, args[1] ?? UNDEF));
    const own = this.library(c, i, name, thisv, args, isNew);
    return own ? this.invoke(c, i, objOf(own), thisv, args, lits) : this.foreign(nativeCall(this, c, i, name, thisv, args, isNew));
  }
  // of a function that calls others with what it has: none of it is what the instruction was given
  foreign(r) { this.fore = join(this.fore, V.withFlags(r, 0)); return r; }
  // a builtin written out for one call, null when left to the runtime
  library(c, i, name, thisv, args, isNew = false) {
    if (!c.fn || !i || isNew !== COLLECTIONS.has(name)) return null;
    const ctx = this.context(c), key = `library ${name} ${args.length} ${c.fn.id} ${i.id}${ctx ? ' in ' + ctx.id : ''}`;
    // one variable can hold lists it is written out for and others, each goes its own way
    const lists = name.startsWith('Array.prototype.') ? thisv.o : EMPTY;
    // versions of the function it is in share it, not all of them take it
    if (this.frozen) { const f = this.byKey.get(key), n = (c.general ?? c).nodes[i.id]; return !c.nodes[i.id]?.general && f?.callers?.has(n) && lists.every(x => f.takes.get(n).has(x)) ? f : null; }
    const n = this.node(c, i);
    if (n.general) return null;
    let f = this.byKey.get(key);
    const how = covers(this, name, thisv, args, c, i), defines = name.startsWith('Object.defineP');
    if (!how || f && f.how !== how) {
      const takes = f?.takes?.get(n);
      if (takes) for (const x of lists) takes.delete(x);
      if (f?.callers?.has(n) && !takes?.size) {
        // what it was already written out for in this turn has to go the general way too
        if (!lists.length) { n.general = true; this.push(n); }
        f.callers.delete(n);
        if (!f.callers.size) f.retired = true;
      }
      return null;
    }
    if (!f) {
      const fn = instance(how === true ? name : how, args.length, c.fn.unit);
      if (!fn) return null;
      f = this.keyed(key, () => this.newCls('func', this.clsOf(this.realm.FunctionPrototype), 'func_' + fn.name));
      f.fn = fn;
      f.definer = `${c.fn.id} ${i.id}`;
      f.how = how;
      f.ctx = ctx;
    }
    (f.callers ??= new Set()).add(n);
    if (lists.length) {
      let takes = (f.takes ??= new Map()).get(n);
      if (!takes) f.takes.set(n, takes = new Set());
      for (const x of lists) takes.add(x);
    }
    if (defines) n.defines = how.split(' ')[1].split('|').map(x => x.split(':')[0]);
    if (f.retired) {
      f.retired = false;
      // what was due meanwhile was passed over
      for (const t of new Set(this.clones.values())) if (t.cls === f) for (const b of t.ssa.blocks) if (t.reach[b.id]) this.pushBlock(t, b.id);
    }
    for (const x of [ thisv, ...args ]) for (const o of x.o) if (!o.realm) { (o.askers ??= new Set()).add(n); (o.lent ??= new Map()).set(n, f); }
    return f;
  }
  manyArgs(f, e) {
    let n = 0;
    const takes = f => { for (const x of f.o) if (x.fn) n = Math.max(n, +x.fn.node.params.length); else if (x.bound && !x.calling) { x.calling = true; takes(this.read(x.bound.f)); x.calling = false; } else if (x.kind === 'native') n = Math.max(n, 4); };
    takes(f);
    const r = [];
    while (n-- > 0) r.push(e);
    return r;
  }
  // with a list, or the function's own arguments
  appliedTo(c, i, f, thisv, list) {
    if (list.f === ARGS && !c.argcs) return this.invoke(c, i, f, thisv, c.args.slice(0, c.argc).map(s => this.read(s)));
    if (list.f === ARGS) { for (const s of c.args) this.escape(this.read(s)); return this.callUnknown([ f, thisv ]); }
    return this.applyTo(c, i, f, thisv, list);
  }
  applyTo(c, i, f, thisv, list) {
    if (list.f & ~(NIL | O | ARGS)) this.throws('TypeError');
    if (!list.o.length && !(list.f & O)) return list.f & ~(NIL | ARGS) ? this.callMany(c, i, f, thisv, UNDEF, OBJECT) : this.invoke(c, i, f, thisv, EMPTY);
    if (list.f & O || list.o.some(x => x.kind !== 'array')) {
      this.escape(list);
      return this.callMany(c, i, f, thisv, ANY, list);
    }
    let e = UNDEF;
    for (const x of list.o) e = join(e, this.read(x.elem));
    return this.callMany(c, i, f, thisv, e, list);
  }
  spreadCall(c, i, f, thisv, list) {
    if (isBot(f) || isBot(list) || isBot(thisv)) return BOT;
    return this.applyTo(c, i, f, thisv, list);
  }
  callMany(c, i, f, thisv, e, list) {
    let r = BOT;
    for (const x of list.o) this.asking(x);
    // Math.max and the like only look at what is in the list, whatever it is
    const looks = !f.f && f.o.length > 0 && f.o.every(x => x.kind === 'native' && SPREADS.has(x.native) && !x.native.startsWith('Array'));
    const any = !looks && (this.callsAny(f) || !f.o.some(isTyped) && ((list.f & ~ARGS) !== 0 || !list.o.every(isTyped))), rest = f.o.filter(x => !isTyped(x));
    if (any) if (!(f.f & O) && rest.every(x => x.kind === 'func')) {
      for (const x of list.o) this.expose(x);
      this.countless(f, e);
      r = this.callKnown(rest, thisv, this.manyArgs(f, join(e, UNDEF)));
    } else { this.escape(f); this.escape(list); r = this.callUnknown([ thisv, e ]); }
    if (f.f & ~O) this.throws('TypeError');
    for (const x of any ? f.o.filter(x => isTyped(x) || x.kind === 'native') : f.o) {
      const one = objOf(x, x.single);
      if (x.kind === 'native') {
        if (SPREADS.has(x.native) && !isBot(e)) {
          // only a list of plain numbers and texts is gone through in place
          if (!x.native.startsWith('Array') && (e.o.length || e.f & (O | BIG | SYM) || !list.o.every(isTyped))) {
            for (const y of list.o) this.expose(y);
            converts(this, e);
            if (e.f & (BIG | SYM)) this.throws('TypeError');
          }
          r = join(r, nativeCall(this, c, i, x.native, thisv, [ e, e ], false));
          // there can be nothing in the list
          if (!x.native.startsWith('Array')) r = join(r, nativeCall(this, c, i, x.native, thisv, [], false));
        }
          else if (PRINTS.test(x.native) && !(list.f & ~ARGS) && list.o.length) r = join(r, nativeCall(this, c, i, x.native, thisv, [ list ], false));
          else { this.escape(list); r = join(r, this.callUnknown([ thisv ])); }
        continue;
      }
      this.countless(one, e);
      r = join(r, this.invoke(c, i, one, thisv, this.manyArgs(one, e)));
    }
    return r;
  }
  countless(f, e) {
    for (const x of f.o) if (x.fn?.usesArguments) {
      if (!x.fn.argsObject) this.argsObject(x.fn);
      this.escape(e);
    } else if (x.bound && !x.calling) {
      x.calling = true;
      this.countless(this.read(x.bound.f), e);
      x.calling = false;
    }
  }
}

// names of fields in the order they are set
class Names extends Set {
  static none = new Map();
  may = Names.none; // those only some path has set, and at which place. -1 when that differs
  mixed = false; // not in one order on all paths
}
const put = (s, k) => {
  if (s === null || s.has(k)) return s;
  const r = new Names(s), at = s.may.get(k);
  r.mixed = s.mixed || at !== undefined && at !== s.size;
  if (at === undefined) r.may = s.may; else { r.may = new Map(s.may); r.may.delete(k); }
  return r.add(k);
};
// with what a call sets
const putAll = (s, r) => {
  let q = s ?? new Names();
  for (const k of r) q = put(q, k);
  const may = [ ...r.may.keys() ].filter(k => !q.has(k));
  if (!may.length && (q.mixed || !r.mixed)) return q;
  const t = new Names(q);
  t.mixed = q.mixed || r.mixed;
  t.may = new Map([ ...q.may, ...may.map(k => [ k, -1 ]) ]);
  return t;
};
const inBoth = (x, y) => {
  const r = new Names([ ...x ].filter(k => y.has(k))), other = [ ...y ].filter(k => x.has(k));
  r.mixed = x.mixed || y.mixed || [ ...r ].some((k, n) => k !== other[n]);
  if (r.size === x.size && r.size === y.size && !x.may.size && !y.may.size) return r;
  r.may = new Map();
  const may = (k, n) => { if (!r.has(k)) r.may.set(k, (r.may.get(k) ?? n) === n ? n : -1); };
  for (const s of [ x, y ]) { [ ...s ].forEach(may); s.may.forEach((n, k) => may(k, n)); }
  return r;
};
// just the names, for a function that others call too
const bare = s => s === null || !s.mixed && !s.may.size ? s : new Names(s);
const sameNames = (x, y) => x.size === y.size && x.mixed === y.mixed && x.may.size === y.may.size && [ ...x.may ].every(([ k, n ]) => y.may.get(k) === n);
// kept with the fields that can be missing, for a kind whose objects have their names in different orders
const ORDER = '\0order';

// where a function goes back to its caller before its end
const LATER = new Set([ 'await', 'yield', 'yieldstar', 'genstart' ]);
// finds fields and variables that can be read before they are set
const checkInit = a => {
  const found = new Set();
  const runs = new Map();
  const all = null; // every field set
  const meet = (x, y) => x === all || x === y ? y : y === all ? x : inBoth(x, y);
  const same = (x, y) => x === y || (x !== all && y !== all && sameNames(x, y));

  // how a function leaves the fields of the this it constructs
  const analyze = (c, cls, before) => {
    const key = c.id + ':' + cls.id;
    let run = runs.get(key);
    if (run) {
      const m = bare(meet(run.before, before));
      if (same(m, run.before) && (run.done || run.active)) return run.after;
      run.before = m;
      if (run.active) { run.again = true; return run.after; }
    } else runs.set(key, run = { before, after: all, active: false, done: false, again: false });
    run.active = true;
    do {
      run.again = false;
      run.after = body(c, cls, run.before);
    } while (run.again);
    run.active = false;
    run.done = true;
    return run.after;
  };
  const absent = (cls, k) => found.add(cls.key + '.' + k);
  const gives = new Set(), other = new Set(); // functions that give back the object they were called on, that can give something else
  const escape = (cls, set) => { for (const [ k, f ] of cls.fields) if (f.exists && set !== all && !set.has(k)) absent(cls, k); };

  // the version of a function that runs, null when none did. general: it is one of several unknown ones
  const version = (f, thisv, args, lits, c, x, general = false) => {
    const t = general ? a.cloneFor(f, ANY, 0, null, true) : a.cloneFor(f, thisv, args.length, lits, false, args, a.noted(c, x));
    return t.reach[0] ? t : null;
  };
  // the functions behind a name that is read or set, and whether their general version runs. null with them when there can be none.
  // false: not known. there: whether it has a field of its own yet
  const accessors = (p, key, get, there = true, out = new Map(), seen = new Set()) => {
    if (seen.has(p)) return out;
    if (p.realm) return out.set(null);
    seen.add(p);
    const f = p.fields.get(key), list = a.protosOf(p), late = p.anyAccess && a.wild(p, key);
    for (const g of [ f?.exists && f.accessor && f, late && p.anyAccess ]) if (g) {
      const v = (get ? g.getter : g.setter).av;
      if (v.f & O || v.o.some(y => y.kind !== 'func')) return false;
      const any = a.callsAny(v);
      for (const y of v.o) out.set(y, any && !isTyped(y));
      if (v.f || !v.o.length) out.set(null);
    }
    if (late || f?.exists && !f.accessor) out.set(null);
    if (f?.exists && !f.absent && !(f.accessor ? f.maybe : !there)) return out;
    if (list === null) return false;
    if (!list.length) out.set(null);
    return list.every(q => accessors(q, key, get, true, out, seen)) && out;
  };

  // a version for objects of several kinds does for each of them
  const runsOn = (t, cls) => t.custom === cls || t.generic;
  // closures with the object can read it any time
  const construct = (list, cls, before) => {
    if (list.some(t => !t || !runsOn(t, cls) && (t.fn.usesThis || t.fn.kind === 'derived') || (t.fn.kind === 'derived' ? t.fn.thisBinding.captured || t.fn.thisBinding.inTry : t.fn.thisBinding))) { escape(cls, before); return before; }
    return list.map(t => runsOn(t, cls) ? analyze(t, cls, before) : before).reduce(meet);
  };

  const body = (c, cls, before) => {
    const ssa = c.ssa, out = new Array(ssa.blocks.length).fill(undefined);
    let after = c.fn.async ? before : all; // what throws in one doesn't get to the caller
    const isThis = new Set(), caught = new Set(ssa.instrs.filter(x => x.op === 'trypush').map(x => x.b.succs[1])), key = c.id + ':' + cls.id;
    // what can be the object, and what is it for sure
    const gave = new Set(), unsure = new Set(), sure = new Set();
    const find = () => {
      sure.clear();
      for (const x of ssa.instrs) {
        const same = (x.op === 'refine' || x.op === 'tdz') && x.a[0];
        if (x.op !== 'this' && x.op !== 'super' && x.op !== 'superspread' && !gave.has(x) && !isThis.has(same)) continue;
        isThis.add(x);
        if (!unsure.has(x) && (!same || sure.has(same))) sure.add(x);
      }
    };
    find();
    let more = false;
    const note = (set, x) => { if (set.has(x)) return; set.add(x); if (gave.has(x)) { find(); more = true; } };
    const run = (t, x, s) => {
      const r = analyze(t, cls, bare(s)), k = t.id + ':' + cls.id;
      if (gives.has(k)) note(gave, x);
      if (!gives.has(k) || other.has(k)) note(unsure, x);
      return r;
    };
    const certain = x => x.a.every(y => !isThis.has(y) || sure.has(y));
    const says = set => { if (!set.has(key)) { set.add(key); if (runs.has(key)) runs.get(key).again = true; } };
    for (let changed = true, first = true; changed; first = false) {
      changed = false;
      for (const b of ssa.blocks) {
        if (!c.reach[b.id]) continue;
        let s = b.id === 0 ? before : undefined;
        b.preds.forEach((p, n) => {
          if (!c.edges[b.first + n] || out[p.id] === undefined) return;
          s = s === undefined ? out[p.id] : meet(s, out[p.id]);
        });
        if (s === undefined) continue;
        // what was tried can have set any before it was left
        if (s !== all && caught.has(b)) { const { mixed } = s; s = new Names(s); s.mixed = mixed; s.may = new Map([ ...cls.fields.keys() ].filter(k => !s.has(k)).map(k => [ k, -1 ])); }
        for (const p of b.phis) if (p.a.some(x => isThis.has(x))) escape(cls, s);
        for (const x of b.ins) {
          const uses = x.a.some(y => isThis.has(y));
          if (LATER.has(x.op)) after = meet(after, s);
          if (x.op === 'super' || x.op === 'superspread') {
            const parent = c.vals[x.a[0].id], made = c.vals[x.id], list = x.op === 'superspread' ? c.vals[x.a[2].id] : null;
            if (parent.f || made.f && !c.generic || !made.o.includes(cls) || made.o.length > 1 && !c.generic || !parent.o.every(f => f.kind === 'func' && f.fn.constructs) || list && !list.o.every(isTyped)) { escape(cls, s); continue; }
            const args = list ? a.manyArgs(parent, list.o.reduce((r, y) => join(r, a.read(y.elem)), UNDEF)) : x.a.slice(2).map(y => c.vals[y.id]);
            s = construct(parent.o.map(f => version(f, made, args, null, c, x)), cls, s);
            continue;
          }
          if (x.op === 'ret') {
            after = meet(after, s);
            if (!sure.has(x.a[0])) says(other);
            if (uses) { says(gives); continue; }
          }
          if (!uses) continue;
          switch (x.op) {
            case 'refine': case 'tdz': case 'typeof': case 'instanceof': case 'br': case 'un': continue;
            case 'rt': if (x.x.name === 'ctorret') continue; break;
            case 'bin': if (x.x.length > 1 && x.x[1] === '=') continue; break;
            case 'getprop': case 'setprop': {
              const get = x.op === 'getprop', args = get ? [] : [ c.vals[x.a[1].id] ];
              if (get) { if (s !== all && !s.has(x.x)) absent(cls, x.x); } else if (isThis.has(x.a[1])) escape(cls, s);
              if (!isThis.has(x.a[0])) continue;
              // an accessor runs with the object as it is
              const there = s === all || s.has(x.x), list = accessors(cls, x.x, get, there);
              let r = undefined;
              if (!list) escape(cls, s); else if (list.size > 1 || !list.has(null)) for (const [ f, any ] of list) {
                const t = f && version(f, objOf(cls, cls.single), args, undefined, c, x, cls.loose || any);
                if (f && !there) absent(cls, x.x);
                if (f && !t) escape(cls, s);
                const q = t ? run(t, x, s) : bare(s);
                if (!t) note(unsure, x);
                r = r === undefined ? q : meet(r, q);
              }
              if (!sure.has(x.a[0])) continue;
              if (r !== undefined && r !== all) s = putAll(s, r);
              if (!get) s = put(s, x.x);
              continue;
            }
            // declared fields
            case 'defprop':
              if (isThis.has(x.a[1])) escape(cls, s);
              if (sure.has(x.a[0])) s = put(s, x.x);
              continue;
            case 'callm': case 'call': {
              const { defines } = c.nodes[x.id] ?? EMPTY;
              if (defines && !c.nodes[x.id].general && isThis.has(x.a[1])) {
                if (sure.has(x.a[1])) for (const k of defines) s = put(s, k);
                continue;
              }
              const from = x.op === 'callm' ? 0 : 1;
              let targets = [], ok = true;
              const args = x.a.slice(from + 1).map(y => c.vals[y.id]);
              const passed = x.a.slice(from + 1).map(y => isThis.has(y)), literal = x.a.slice(from + 1).map(litOf);
              const add = (f, thisv, own, args, passed, lits) => {
                const any = a.callsAny(f);
                for (const t of f.o) {
                  if (t.kind === 'native') {
                    if (t.native === 'Function.prototype.call') add(thisv, args[0] ?? UNDEF, passed[0], args.slice(1), passed.slice(1), lits.slice(1));
                      else if (t.native === 'Function.prototype.apply') {
                        if (passed[1]) ok = false;
                        const list = args[1] ?? UNDEF;
                        add(thisv, args[0] ?? UNDEF, passed[0], list.f === ARGS ? c.args.slice(0, c.argc).map(s => s.av) : a.manyArgs(thisv, UNDEF), [], []);
                      } else if (own || passed.includes(true)) ok = false;
                    continue;
                  }
                  if (t.kind !== 'func') { ok = false; continue; }
                  if (passed.includes(true)) ok = false;
                  if (own) {
                    if (thisv.o.length !== 1 || thisv.f || t.fn.thisBinding) ok = false;
                      else targets.push(version(t, thisv, args, lits, c, x, any && !isTyped(t)));
                  }
                }
              };
              const o = c.vals[x.a[0].id];
              if (x.op === 'callm') {
                if (isThis.has(x.a[0]) && s !== all && !s.has(x.x.key) && a.field(cls, x.x.key).exists) absent(cls, x.x.key);
                for (const [ recv, f ] of a.methods(c, o, x.x.key)) add(f, recv, isThis.has(x.a[0]), args, passed, literal);
              } else add(o, c.vals[x.a[1].id], isThis.has(x.a[1]), args, passed, literal);
              if (!ok || targets.includes(null) || isThis.has(x.a[0]) && x.op === 'call') { escape(cls, s); continue; }
              let r = undefined;
              for (const t of targets) {
                const q = run(t, x, s);
                r = r === undefined ? q : meet(r, q);
              }
              if (targets.length && r !== undefined && r !== all && certain(x)) s = putAll(s, r);
              continue;
            }
          }
          escape(cls, s);
        }
        const old = out[b.id];
        if (old === undefined || !same(old, s)) { out[b.id] = s; changed = true; }
      }
      if (more) { changed = true; more = false; }
      if (first && !changed) break;
    }
    return after;
  };

  // the names a listing of c shows, but for numbers, which always come first
  const shown = (c, names) => [ ...names ].filter(k => { const f = c.fields.get(k); return f?.exists && f.e !== false && !isPrivate(k) && !isSymbolName(k) && !/^\d+$/.test(k); });
  const orders = new Map(), spreads = [], ordered = (c, set) => {
    const names = set.mixed ? null : shown(c, set), had = orders.get(c);
    orders.set(c, had === undefined || had !== null && had.join('\0') === names?.join('\0') ? names : null);
  };
  for (const c of a.clones.values()) for (const x of c.ssa.makes ??= c.ssa.instrs.filter(x => x.op === 'new' || x.op === 'newspread' || x.op === 'object')) {
    if (!c.reach[x.b.id]) continue;
    a.at = c;
    if (x.op !== 'object') {
      const list = x.op === 'newspread' ? c.vals[x.a[1].id] : null;
      if (list && isBot(list)) continue;
      const args = list ? a.manyArgs(c.vals[x.a[0].id], list.o.reduce((r, y) => join(r, a.read(y.elem)), UNDEF)) : x.a.slice(1).map(y => c.vals[y.id]);
      const of = c.vals[x.a[0].id], many = of.f & O || of.o.filter(f => !isTyped(f)).length > 1;
      for (const f of of.o) {
        if (f.kind !== 'func' || !f.fn.constructs) continue;
        const cls = a.constructed(f, c, x);
        if (cls.leaked) continue;
        const after = construct([ version(f, objOf(cls), args, list ? null : x.a.slice(1).map(litOf), c, x, (many || list) && !isTyped(f)) ], cls, new Names());
        if (after !== all) { escape(cls, after); ordered(cls, after); }
      }
    } else {
      const cls = a.siteCls('object', x.x.node, a.realm.ObjectPrototype), keys = new Names(x.x.keys);
      if (cls.leaked) continue;
      if (x.uses.some(u => u.op === 'rt' && u.x.name === 'objspread' && u.a[0] === x)) { spreads.push([ c, x, cls ]); continue; }
      escape(cls, keys);
      ordered(cls, keys);
    }
  }
  for (const c of a.classes) if (c.kind === 'object' && !c.leaked && c.key?.startsWith('object ') && !c.ctor && !c.keys) escape(c, new Set());
  // those known from the start
  for (const c of a.classes) if (c.kind === 'object' && isTyped(c)) for (const o of c.insts) ordered(c, new Names([ ...o.props ].filter(([ , q ]) => q.e).map(([ k ]) => k)));
  // fields are found in any order, names are listed in this one
  const arrange = () => {
    let moved = false;
    for (const [ c, names ] of orders) {
      const set = new Set(names);
      if (names === null || [ ...c.fields.keys() ].filter(k => set.has(k)).join('\0') === names.join('\0')) continue;
      for (const k of names) { const f = c.fields.get(k); c.fields.delete(k); c.fields.set(k, f); }
      moved = true;
    }
    return moved;
  };
  arrange();
  // a copy has the order of what it is a copy of, which can be a copy too
  const others = new Map(orders);
  for (let left = spreads.length + 1, moved = true; moved; ) {
    if (left-- === 0) { for (const [ , , cls ] of spreads) orders.set(cls, null); break; }
    for (const [ , , cls ] of spreads) if (others.has(cls)) orders.set(cls, others.get(cls)); else orders.delete(cls);
    for (const [ c, x, cls ] of spreads) {
      const sure = new Set(x.x.keys);
      let keys = new Names(sure);
      for (const u of [ ...x.uses ].sort((p, q) => p.id - q.id)) if (u.a[0] === x && u.b === x.b) {
        if (u.op === 'defprop') keys = put(keys, u.x);
        if (u.op !== 'rt') continue;
        const from = u.x.name === 'objspread' ? c.vals[u.a[1].id] : null;
        if (!from) { if (/^def/.test(u.x.name)) keys.mixed = true; continue; }
        if (from.f || !from.o.length) continue;
        const lists = from.o.map(y => shown(y, y.fields.keys()));
        if (lists.some(l => l.join('\0') !== lists[0].join('\0'))) keys.mixed = true;
        for (const k of lists[0]) keys = put(keys, k);
        for (const [ k ] of from.o[0].fields) if (from.o.every(y => { const f = y.fields.get(k); return f?.exists && !f.absent && f.e !== false && !f.hid; })) sure.add(k);
      }
      escape(cls, sure);
      ordered(cls, keys);
    }
    moved = arrange();
  }
  for (const [ c, names ] of orders) if (names === null && c.listed && isTyped(c)) absent(c, ORDER);

  return found;
};

const checkVars = (a, found) => {
  // undefined is seen when a read can come before every write
  const need = new Set();
  for (const c of a.clones.values()) {
    for (const x of c.ssa.scopes ??= c.ssa.ops.has('newenv') ? c.ssa.instrs.filter(x => x.op === 'newenv') : []) if (c.reach[x.b.id]) {
      const vars = x.x.env.filter(b => b.kind === 'var' && !need.has(b)), early = new Set(), seen = new Map();
      const stack = [ [ x.b, x.b.ins.indexOf(x) + 1, new Set(vars) ] ];
      while (stack.length) {
        const [ blk, from, open ] = stack.pop();
        for (let n = from; n < blk.ins.length && open.size; n++) {
          const y = blk.ins[n];
          if (y.op === 'setvar') open.delete(y.x);
          else if (y.op === 'getvar') { if (open.delete(y.x)) early.add(y.x); }
          else if (y.op === 'closure') {
            const read = y.x.outer;
            if (read) for (const b of open.size < read.size ? open : read) if (open.has(b) && read.has(b)) { open.delete(b); early.add(b); }
          }
        }
        for (const s of blk.succs) if (c.reach[s.id]) {
          if (open.size === 0) break;
          if (s.preds.length === 1 && blk.succs.length === 1) { stack.push([ s, 0, open ]); break; }
          let had = seen.get(s);
          if (!had) seen.set(s, had = new Set());
          const next = new Set();
          for (const b of open) if (!had.has(b) && !early.has(b)) { had.add(b); next.add(b); }
          if (next.size) stack.push([ s, 0, next ]);
        }
      }
      for (const b of vars) if (early.has(b)) need.add(b);
    }
  }
  for (const b of need) found.add('var ' + b.id);
};

// versions are for known arguments, larger functions get fewer
const SMALL = 60, MUCH = 2000, WIDE = 20000;
const oneVersion = (a, modes) => {
  const knows = av => av instanceof AV && av.o.some(x => isTyped(x) || x.kind === 'native' && x.native in V.ELEMENTS), tells = av => av instanceof AV && !(av.f & O) && ((av.f & ~NIL) !== 0 || av.o.length > 0);
  const given = c => c.fn.usesThis && !c.fn.arrow ? [ c.thisv, ...c.args ] : c.args;
  const held = (c, b) => { for (let e = c.env instanceof EnvD ? c.env : null; e; e = e.parent) if (e.scope === b.scope) return a.rootEnv(e).vars.get(b)?.av; };
  // closures of one place that find different things around them
  const apart = own => {
    const [ c ] = own;
    if (own.size === 1 || [ ...own ].every(x => a.rootEnv(x.env) === a.rootEnv(c.env))) return false;
    for (const b of new Set(c.ssa.instrs.filter(x => x.op === 'getvar').map(x => x.x))) {
      const all = [ ...own ].map(x => held(x, b));
      if (all.some(knows) && all.some(x => x !== all[0])) return true;
    }
    return false;
  };
  let found = false;
  for (const [ fn, per ] of a.perFn) {
    if (modes.has(fn) || fn.program || fn.cls && fn.constructs || fn.async || fn.generator || !per.list.length) continue;
    const own = new Set(per.list.filter(c => !c.generic)), size = per.list[0].ssa.instrs.length;
    const open = per.list.some(c => c.generic && c.cls.leaked);
    // a version of a function is one of everything in it too
    const wide = open && fn.node.end - fn.node.start > WIDE;
    if (!wide && (!own.size || size <= SMALL && own.size < 3)) continue;
    let mode;
    if (wide) mode = 'general';
    else if ([ ...own ].some(c => given(c).some(s => knows(s.av))) || apart(own)) {
      if (own.size === 1 || size * (own.size - 1) <= ([ ...own ].some(c => c.within !== null) ? 4 * MUCH : MUCH)) continue;
      mode = 'shared';
    } else if (open) {
      if (own.size === 1 && [ ...own ].some(c => given(c).some(s => tells(s.av)))) continue;
      mode = 'general';
    }
      else if (own.size > 1) mode = 'shared';
      else continue;
    modes.set(fn, mode);
    found = true;
  }
  return found;
};

// not worth telling apart when most end up in the same variables
const PASSES = new Set([ 'phi', ...COPIES ]);
const meet = (a, cls, places, written) => {
  const owner = new Map(), up = places.map((_, n) => n), size = places.map(() => 1), root = n => { while (up[n] !== n) n = up[n]; return n; };
  const has = av => av instanceof AV && av.o.includes(cls);
  for (let n = 0; n < places.length; n++) {
    const seen = new Set(), work = [ places[n] ];
    const reach = (x, passing) => {
      if (seen.has(x)) return;
      seen.add(x);
      if (!passing) {
        const o = owner.get(x);
        if (o !== undefined) {
          const p = root(o), q = root(n);
          if (p !== q) { up[q] = p; size[p] += size[q]; }
          return;
        }
        owner.set(x, n);
      }
      work.push(x);
    };
    while (work.length) {
      const x = work.pop();
      if (x instanceof Slot) { for (const r of x.readers) if (has(r.c.vals[r.i.id])) reach(r, r.i.op === 'param' || r.i.op === 'this'); continue; }
      const { c, i } = x;
      const into = node => { for (const s of written.get(node) ?? []) reach(s, s.given === true); };
      if (i.op === 'new') into(x);
      for (const u of i.uses) {
        const node = c.nodes[u.id];
        if (!node) continue;
        if (PASSES.has(u.op) && has(c.vals[u.id])) reach(node, u.op !== 'phi');
        into(node);
      }
    }
  }
  return Math.max(...size) * 2 > places.length;
};
// constructors whose objects hold different things in different places, like lists
const holders = a => {
  const places = new Map(), within = new Map(), protos = new Map(), split = new Set();
  const note = (map, k, v) => { const l = map.get(k); if (l) l.add(v); else map.set(k, new Set([ v ])); };
  for (const c of new Set(a.clones.values())) for (const x of c.ssa.instrs) if (x.op === 'new' && c.reach[x.b.id]) {
    for (const f of c.vals[x.a[0].id].o) if (f.kind === 'func' && f.fn.constructs) {
      const cls = a.constructed(f, c, x);
      note(places, maker(f), c.nodes[x.id]);
      note(protos, maker(f), cls);
      if (c.custom?.ctor) note(within, maker(f), c.custom);
    }
  }
  const mixed = (av, depth = 0) => {
    const kinds = new Set();
    for (const x of av.o) if (!x.realm) kinds.add(x.kind === 'func' ? x.fn : x);
    if (kinds.size + ((av.f & (NUM | BOOL)) !== 0) + ((av.f & S) !== 0) > 1) return true;
    return depth < 2 && av.o.some(x => x.kind === 'array' && !x.leaked ? mixed(x.elem.av, depth + 1) : x.held !== undefined && x.held !== null && (mixed(x.held.av, depth + 1) || mixed(x.kept.av, depth + 1)));
  };
  const made = new Map();
  for (const [ fn, l ] of protos) for (const cls of l) made.set(cls, fn);
  for (const [ fn, l ] of protos) for (const cls of l) if (cls.leaked ? cls.crowd : [ ...cls.fields.values() ].some(f => f.exists && !f.accessor && mixed(f.av))) split.add(fn);
  const written = new Map(), some = new Set([ ...split ].flatMap(fn => [ ...protos.get(fn) ]));
  for (const s of slots) if (s.writers && s.av.o.some(x => some.has(x))) for (const n of s.writers) { const l = written.get(n); if (l) l.push(s); else written.set(n, [ s ]); }
  for (const fn of split) if (places.get(fn).size > 1 && [ ...protos.get(fn) ].some(cls => meet(a, cls, [ ...places.get(fn) ], written))) split.delete(fn);
  for (let more = true; more;) {
    more = false;
    for (const fn of split) for (const c of within.get(fn) ?? []) { const by = made.get(c); if (by && !split.has(by)) { split.add(by); more = true; } }
  }
  // analyzing twice is only for programs these are a good part of
  return split.size * 10 > protos.size && [ ...split ].some(fn => places.get(fn).size > 1) ? split : null;
};

export default (it, root, rest) => {
  let a = understand(new Analysis(it, root, rest, null), it, root);
  const split = holders(a);
  if (split !== null) {
    a.slots = slots;
    a.forgetFlow();
    a.release(true);
    a = understand(new Analysis(it, root, rest, split), it, root);
  }
  while (a.again()) { a.settleAll(); initialized(a); }
  a.slots = slots;
  slots = null;
  return a;
};
const understand = (a, it, root) => {
  const { modes } = a;
  a.standIns = new Map();
  for (const x of root.node.body) if (x._builtinShadow) {
    const c = a.clsOf(it.rootEnv.cells.get(x.id._b).value);
    a.standIns.set(x.id.name, c);
    a.loosen(c);
  }
  a.settleAll();
  // versions are chosen once, by what was found so far
  if (oneVersion(a, modes)) {
    a.unite(modes.keys());
    a.settleAll();
    a.sweep();
    while (a.alike()) { a.settleAll(); a.sweep(); }
  }
  return initialized(a);
};
// fields and variables read before they are set
const initialized = a => {
  const { absent } = a;
  for (;;) {
    const found = checkInit(a);
    checkVars(a, found);
    const fresh = [ ...found ].filter(k => !absent.has(k));
    if (!fresh.length) return a;
    for (const k of fresh) absent.add(k);
    a.addAbsent(new Set(fresh));
    a.settleAll();
  }
};
