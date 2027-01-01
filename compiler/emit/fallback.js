// operations the analysis knows too little about, as syntax over values that exist
import { HObj, HOLE } from '../analyze/interp.js';
import { LENGTH, AV, ARGS, U, S, I, buffers, NZ, O, BIG, SYM, BOOL, NUM, NIL, ANY, OBJECT, STRING, NUMBER, BOOLEAN, PRIMITIVE, SYMBOL, join, constAV, constOf, isBot, isTyped, inside, isPrivate, isSymbolName, symbolOf, symbolName, withFlags, objOf, isStatic, TDZ } from '../analyze/value.js';
import { valueRep, SIZE, CTYPE } from './layout.js';
import { TYPES } from '../types.js';
import { C, piece, num32 } from './c.js';
import { single } from '../library/annotations.js';
import { cnum, KIND, FUNC_B, ARRAY_B, unpacked, packer, isWrapper } from './index.js';
import { libraryName } from '../library/names.js';
import ops, { ident, literal, memberAt } from './ops.js';
import general, { hashOf } from './general.js';
import guess from './guess.js';
import { asked } from '../analyze/specialize.js';
import { tested, isNumberName } from '../analyze/index.js';
import { PRINTS, regexOf } from '../analyze/natives.js';

const IDENT = /^[A-Za-z_$][\w$]*$/;
const slotOf = at => +/^M\(Raw8, IMG \+ (\d+), 0\)$/.exec(at)[1];
let symbolNode = null;
// once a program is written
export const release = () => { symbolNode = null; };
const keyNode = key => isSymbolName(key) ? symbolNode(symbolOf(key)) : literal(key);
const member = (object, name) => {
  const key = String(name);
  return isSymbolName(key) ? memberAt(object, symbolNode(symbolOf(key))) : IDENT.test(key) ? { type: 'MemberExpression', object, property: ident(key), computed: false, optional: false } : memberAt(object, literal(key));
};
// of a path from something global
const copyOf = n => n.type === 'MemberExpression' ? { type: 'MemberExpression', object: copyOf(n.object), property: n.computed ? n.property : ident(n.property.name), computed: n.computed, optional: false } : ident(n.name);
const callOf = (callee, args, thisv = null) => ({ type: 'CallExpression', callee, arguments: args, optional: false, ...(thisv ? { _thisArg: thisv } : {}) });

const HOST_TYPES = { __proto__: null, bound: 'function', Date: 'date', Map: 'map', Set: 'set', WeakMap: 'weakmap', WeakSet: 'weakset', Promise: 'promise', ArrayBuffer: 'arraybuffer', DataView: 'dataview', Uint8Array: 'uint8array', Float64Array: 'float64array', Int32Array: 'int32array', Uint32Array: 'uint32array', Uint16Array: 'uint16array', Int8Array: 'int8array', Int16Array: 'int16array', Float32Array: 'float32array', Uint8ClampedArray: 'uint8clampedarray', BigInt64Array: 'bigint64array', BigUint64Array: 'biguint64array' };
// null when only told apart at runtime
const hostType = name => Object.hasOwn(HOST_TYPES, name) ? TYPES[HOST_TYPES[name]] : null;
const typeOfAV = av => {
  if (!av.o.length) {
    if (!av.f) return null;
    if (!(av.f & ~(NUM | NZ))) return TYPES.number;
    if (!(av.f & ~BOOL)) return TYPES.boolean;
    return av.f === U ? TYPES.undefined : av.f === BIG ? TYPES.bigint : av.f === SYM ? TYPES.symbol : null;
  }
  if (av.f || av.o.some(isTyped)) return null; // the general code does not look into those
  let t = null;
  for (const o of av.o) {
    const x = o.kind === 'array' ? TYPES.array : o.kind === 'func' || o.kind === 'native' ? TYPES.function : o.kind === 'host' ? hostType(o.type) : null;
    if (x == null || t !== null && t !== x) return null;
    t = x;
  }
  return t;
};

export default (Body, Emitter) => {
  const B = Body.prototype, E = Emitter.prototype;
  Object.assign(E, ops(B));
  general(Body, Emitter, typeOfAV);
  guess(Body, Emitter);

  B.arg = function (v) {
    if ('text' in v) return v;
    if (v.t && v.t.ir !== 'jsval' && v.t.ir !== 'f64') { const ir = v.t.ir === 'u64' ? 'i64' : v.t.ir; return piece(C[ir], `(${ir})(${v.code})`); }
    switch (v.rep) {
      case 'f64': if (!(v.av.f & U)) return piece(C.f64, `(${v.code})`); break;
      case 'i32': return piece(C.i32, `(${v.code})`);
      case 'x': return piece(C.jsval, 'porf_unpack(JV_UNDEFINED_BITS)');
    }
    if ((single(v.t) !== null || v.rep === 'b') && !v.effect && !/\x01[FSQ]/.test(v.code)) return piece(C.jsval, this.em.conv(v, 'jv'));
    let code = this.em.conv(v, 'box');
    if (/\x01[FSQ]/.test(code) || v.effect) code = this.temp('u64', code);
    return piece(C.jsval, unpacked(code, v.av));
  };
  B.operand = function (v) {
    if (v.av.f === ARGS && !v.av.o.length) v = { av: OBJECT, rep: 'box', code: this.listFrom(null, v, 0) };
    const k = constOf(v.av);
    if (k) {
      if (k.v === undefined) return ident('undefined');
      if (typeof k.v !== 'symbol' && typeof k.v !== 'bigint') return literal(k.v);
    }
    const o = this.layout.isConst(v.av) && !v.av.sym && (v.av.inst ?? v.av.o[0]?.single);
    if (o && this.a.clsOf(o).realm) return this.em.realmNode(o);
    // _unknown: it could also be the global object
    return { type: 'Value', v: v.maybeGlobal ? v : { ...v, maybeGlobal: (v.av.f & O) !== 0 || v.av.o.some(x => x.single && x.single === this.a.realm.global) } };
  };
  B.operands = function (args) { return args.map(x => this.operand(x)); };
  B.result = function (r, av = ANY) {
    if (r.type === C.none) { this.line(`${r.text};`); return { ...this.em.constV(undefined), done: true }; }
    const any = r.type === C.jsval, t = this.temp(any ? 'jsval' : 'double', any ? r.text : `(double)${r.text}`);
    return any ? { av, rep: 'box', code: `${packer(av)}(${t})`, done: true } : { av: av.f & NUM && !(av.f & ~(NUM | NZ)) && !av.o.length ? av : NUMBER, rep: 'f64', code: t, done: true };
  };
  B.gen = function (node, av = ANY) { const v = this.evaluate(node, av); return v.rep === 'jv' ? { ...v, rep: 'box', code: this.em.conv(v, 'box') } : v; };
  B.genVoid = function (node) { this.evaluate(node); };
  B.builtin = function (name, args, av = ANY) { return this.result(this.link.call(name, args.map(x => this.arg(x))), av); };
  B.builtinVoid = function (name, args) { const { type, text } = this.link.call(name, args.map(x => this.arg(x))); this.line(`${type === C.none ? '' : '(void)'}${text};`); };
  B.full = function (i) { return (this.slow ?? this).av(i); };
  B.give = function (i, node) {
    if (this.used.has(i) && !this.known(i)) this.assign(i, this.gen(node, this.full(i))); else this.genVoid(node);
  };
  B.isGeneral = function (i) { return !!i && !!this.v.nodes[i.id]?.general; };

  E.ownName = function (name) { const own = libraryName(name); return this.link.isName(own) ? own : null; };
  E.realmNode = function (o) {
    if (!this.realmPaths) {
      const paths = this.realmPaths = new Map([ [ this.a.realm.global, ident('globalThis') ] ]);
      const visit = (o, node, depth) => {
        if (!(o instanceof HObj) || paths.has(o)) return;
        paths.set(o, node);
        const given = this.a.it.touched.get(o);
        if (depth < 3) for (const [ k, p ] of o.props) if (typeof k === 'string' && k !== 'constructor' && !this.a.own.has(p.v) && !given?.has(k)) visit(p.v, member(node, k), depth + 1);
      };
      for (const [ name, v ] of this.a.realm.globals) visit(v, ident(name), 0);
      visit(this.a.realm.FunctionPrototype, member(ident('Function'), 'prototype'), 1);
    }
    const own = o.native && this.ownName(o.native);
    if (own && (!this.realmPaths.has(o) || this.link.replaced(own))) return ident(own);
    const n = this.realmPaths.get(o);
    if (!n) throw new Error(`no name for ${o.native ?? o.kind} ${[ ...o.props.keys() ].slice(0, 6)} ${o.props.get("constructor")?.v?.native}`);
    return copyOf(n);
  };
  B.realmValue = function ({ o, key }) { const n = this.em.realmNode(o); return this.gen(key === null ? n : member(n, key)).code; };

  B.genericBinaryOp = function (i, op, a, b) {
    this.give(i, { type: 'BinaryExpression', operator: op, left: this.operand(a), right: this.operand(b) });
  };
  B.genericOrder = function (op, a, b) {
    const side = v => {
      if (!(v.av.f & ~(NUM | NZ)) && !v.av.o.length) return { test: null, num: this.f64(v), jv: () => this.em.conv(v, 'jv') };
      const t = this.temp('jsval', this.em.conv(v, 'jv'));
      return { test: `JISNUM(${t})`, num: `${t}.val`, jv: () => t };
    };
    const x = side(a), y = side(b);
    const slow = this.em.helper(`#order${op}`, [ { name: '#a', type: C.jsval }, { name: '#b', type: C.jsval } ], C.i32, h => {
      const r = h.gen({ type: 'BinaryExpression', operator: op, left: h.operand({ av: ANY, rep: 'jv', code: 'ta' }), right: h.operand({ av: ANY, rep: 'jv', code: 'tb' }) }, BOOLEAN);
      h.line(`return ${this.em.conv(r, 'b')};`);
    });
    return `(${[ x.test, y.test ].filter(Boolean).join(' && ')} ? ${x.num} ${op} ${y.num} : ${slow}(${x.jv()}, ${y.jv()}))`;
  };
  B.genericBinary = function (i, a, b) { this.genericBinaryOp(i, i.x, a, b); return null; };
  B.genericStep = function (i, a, b) {
    const step = () => this.give(i, { type: 'BinaryExpression', operator: constOf(b.av).v > 0 ? '+' : '-', left: this.operand(a), right: { type: 'Literal', bigint: '1' } });
    if (!(a.av.f & BIG)) return this.genericBinary(i, a, b);
    if (!(a.av.f & ~BIG) && !a.av.o.length) return step(), null;
    this.line(`if (${this.hasType(a, 'bigint')}) {`);
    step();
    this.line('} else {');
    this.genericBinary(i, a, b);
    this.line('}');
    return null;
  };
  B.genericUnary = function (i, v) { this.give(i, { type: 'UnaryExpression', operator: i.x, prefix: true, argument: this.operand(v) }); };
  B.genericTypeof = function (i, v) { this.give(i, { type: 'UnaryExpression', operator: 'typeof', prefix: true, argument: this.operand(v) }); };
  // the last shape found to have it is kept
  B.privateCheck = function (o, key) {
    const code = this.temp('u64', this.em.conv(o, 'box'));
    this.line('{ static u32 seen;');
    this.line(`if (UNLIKELY(${code} < JV_PATTERN || ((u32)(${code} >> 43) & 0xFF) != ${TYPES.object} || !seen || *(u16*)(MEM + (u32)${code} + 6) != seen)) {`);
    this.line(`seen = (u32)${this.em.conv(this.builtin('__Porffor_private_check', [ { av: o.av, rep: 'box', code }, this.em.constV(key) ], NUMBER), 'f64')};`);
    this.line('} }');
  };
  B.byProxy = function (o, proxy, other) {
    const x = { ...o, rep: 'box', code: this.temp('u64', this.em.conv(o, 'box')) };
    this.line(`if (UNLIKELY(((u32)(${x.code} >> 43) & 0xFF) == ${TYPES.proxy})) {`);
    proxy(x);
    this.line('} else {');
    other(x);
    this.line('}');
  };
  B.genericGet = function (i, o, key) {
    if (isPrivate(key) && this.link.proxies()) return this.byProxy(o, o => {
      const v = this.builtin('__Porffor_private_load', [ o, this.em.constV(key) ], this.full(i));
      if (this.used.has(i) && !this.known(i)) this.assign(i, v); else this.line(`(void)${v.code};`);
    }, o => this.give(i, member(this.operand(o), key)));
    this.give(i, member(this.operand(o), key));
  };
  const nameOf = k => { const x = constOf(k.av); return x && typeof x.v === 'string' && String(Number(x.v)) !== x.v ? x.v : null; };
  B.genericElem = function (i, o, k) {
    const name = nameOf(k);
    if (name !== null) return this.genericGet(i, o, name);
    if (!(k.av.f & NUM) || !this.used.has(i) || this.known(i) || this.rare || !this.repeats(i) && !this.near()) return this.otherElem(i, o, k);
    const b = this.temp('u64', this.em.conv(o, 'box')), box = k.av.f & ~(NUM | NZ) || k.av.o.length ? this.temp('u64', this.em.conv(k, 'box')) : null;
    const at = box ? `ISNUM(${box}) ? d2idx(UD(${box})) : -1` : this.index(k);
    const x = this.temp('u64', `(${b} >> 43) == (${ARRAY_B} >> 43) ? arr_stored((u32)${b}, (u64)(${at})) : 0`);
    this.line(`if (LIKELY(${x} != 0)) {`);
    this.assign(i, { av: this.full(i), rep: 'box', code: x });
    if (this.full(i).f & NUM) {
      const d = `d${this.temps++}`;
      this.line(`} else { double ${d}; if (ISBUFFER(${b}) && typed_elem(${b}, (u64)(${at}), &${d})) {`);
      this.assign(i, { av: NUMBER, rep: 'f64', code: d });
      this.line('} else {');
    } else this.line('} else { {');
    const { loops } = this.f, { slowly } = this;
    this.f.loops = 0;
    this.slowly = true;
    this.otherElem(i, { ...o, rep: 'box', code: b }, box ? { ...k, rep: 'box', code: box } : k);
    this.f.loops = loops;
    this.slowly = slowly;
    this.line('} }');
  };
  // several elements of an unknown list in a row: whether it is a plain list and has them is asked once, and so is whether
  // those that have to be numbers are. after anything unusual the rest of the row goes the usual way
  const SPAN = 1024;
  const plain = av => !(av.f & (O | ARGS)) && !av.o.length;
  const indexAt = (b, i) => constOf(b.av(i.a[1])).v;
  const isNumber = av => av instanceof AV && av.f !== 0 && !(av.f & ~(NUM | NZ)) && !av.o.length;
  // known classes among unknown objects: only these go the usual way
  const mixed = av => av.o.some(isTyped);
  // some of what it can be is a list, an object in the general format
  const loosely = (av, kind) => (av.f & O) !== 0 || av.o.some(x => x.kind === kind && !isTyped(x));
  // known arrays read and written at fixed places: whether they are long enough is asked once for a stretch of code, for all of
  // them that are there by then. where one isn't, the general version goes on
  const ROW = 256;
  const arraysOnly = av => av instanceof AV && !(av.f & ~NIL) && av.o.length > 0 && av.o.every(x => x.kind === 'array' && isTyped(x));
  const SURE = { asked: true };
  B.findRows = function () {
    const kept = x => { const v = this.av(x); return v instanceof AV && !(v.f & (O | ARGS)) && v.o.every(isTyped); };
    // can't make an array shorter
    const still = i => {
      switch (i.op) {
        case 'const': case 'phi': case 'env': case 'param': case 'this': case 'refine': case 'tdz': case 'typeof': case 'getvar': case 'setvar': case 'getmem': case 'setmem': case 'array': return true;
        case 'rt': return i.x.name === 'coercible';
        case 'toprim': return plain(this.av(i.a[0]));
        case 'un': return i.x === '!' || plain(this.av(i.a[0]));
        case 'bin': return /^[!=]==$/.test(i.x) || i.a.every(x => plain(this.av(x)));
        case 'getprop': return kept(i.a[0]) && !this.runs(this.av(i.a[0]), i.x);
        case 'setprop': return i.x !== 'length' && kept(i.a[0]) && !this.runs(this.av(i.a[0]), i.x);
        case 'getelem': case 'setelem': return isNumber(this.av(i.a[1])) && (arraysOnly(this.av(i.a[0])) || buffers(this.av(i.a[0])) !== null && (i.op === 'getelem' || plain(this.av(i.a[2]))));
      }
      return false;
    };
    // the place, -1 when that isn't known or nothing being there is no surprise
    const placeOf = i => {
      if (i.op === 'getelem' ? !i.uses.length || i.x === 'sure' || isBot(this.av(i)) || this.isConst(i) || (isNumber(withFlags(this.av(i), ~U)) ? asked(i) : tested(i)) : i.op !== 'setelem') return -1;
      if (this.c.appends?.get(i) || !arraysOnly(this.av(i.a[0])) || i.a.some(x => isBot(this.av(x)))) return -1;
      const k = constOf(this.av(i.a[1]))?.v, { f, o } = this.av(i.a[0]);
      if (!f && o.every(x => inside(x, this.av(i.a[1])))) return -1;
      return Number.isInteger(k) && k >= 0 && k < ROW ? k : -1;
    };
    this.rows = new Map();
    this.asks = new Map();
    for (const b of this.c.ssa.blocks) if (this.v.reach[b.id]) {
      let open = new Map();
      const read = new Map(), same = new Map(), long = new Map(), at = new Map(b.ins.map((i, n) => [ i, n ]));
      const baseOf = v => { while (v.op === 'refine' || v.op === 'tdz') v = v.a[0]; return this.isConst(v) ? this.em.literal(this.av(v), 'ref') : same.get(v) ?? v; };
      const there = (x, i) => typeof x === 'string' || arraysOnly(this.av(x)) && (x.b !== b || !at.has(x) || at.get(x) < at.get(i));
      const close = () => {
        let ask = null;
        const done = () => { if (ask && ask.rows.reduce((n, r) => n + r.of.length, 0) > 1) { this.asks.set(ask.first, ask.rows); for (const r of ask.rows) for (const i of r.of) this.rows.set(i, r); } };
        for (const r of open.values()) {
          if (ask && there(r.base, ask.first)) { ask.rows.push(r); continue; }
          done();
          ask = { first: r.of[0], rows: [ r ] };
        }
        done();
        open = new Map();
      };
      for (const i of b.ins) {
        if (i.op === 'getvar') {
          const key = `${i.x.id} ${i.a[0].id}`;
          if (read.has(key)) same.set(i, read.get(key)); else read.set(key, i);
        } else if (i.op === 'setvar') read.clear();
          else if (i.op === 'array') long.set(i, i.a.length);
        const k = placeOf(i);
        if (k !== -1) {
          const base = baseOf(i.a[0]), n = long.get(base);
          if (n !== undefined) {
            if (k < n) this.rows.set(i, SURE); else if (i.op === 'setelem') long.set(base, k + 1);
            continue;
          }
          let r = open.get(base);
          if (!r) open.set(base, r = { base, of: [], size: 0, asked: false });
          r.of.push(i);
          r.size = Math.max(r.size, k + 1);
        } else if (!still(i)) { close(); read.clear(); long.clear(); }
      }
      close();
    }
  };
  B.askRows = function (i) {
    const rows = this.asks?.get(i)?.filter(r => !this.viewOf(r.of[0]));
    if (!rows?.length) return;
    const tests = rows.map(r => `LEN(${typeof r.base === 'string' ? r.base : this.em.conv(this.val(arraysOnly(this.av(r.base)) ? r.base : r.of[0].a[0]), 'ref')}) < ${r.size}u`);
    this.line(`if (UNLIKELY(${tests.length > 1 ? tests.map(t => `(${t})`).join(' | ') : tests[0]})) ${this.exit(i)}`);
    for (const r of rows) r.asked = true;
  };
  B.reached = function (i) { return !!this.rows?.get(i)?.asked; };
  B.findSpans = function (still) {
    if (this.c.fn.program || this.c.fn.async || this.c.fn.generator || isWrapper(this.c)) return;
    const at = i => { const k = constOf(this.av(i.a[1]))?.v; return Number.isInteger(k) && k >= 0 && k < SPAN ? k : -1; };
    const listed = i => { const { f, o } = this.av(i.a[0]); return !(f & ARGS) && i.a.every(x => !isBot(this.av(x))) && loosely(this.av(i.a[0]), 'array') && o.every(x => !isTyped(x) || x.kind === 'array' && isBot(x.extra.av)) && at(i) !== -1 && !this.c.appends?.get(i) && (i.op === 'setelem' || this.used.has(i) && !this.known(i)); };
    const leaves = i => this.fast && this.v.checks.has(i);
    // in a version that assumes nothing, what is only stored again or counted with is most likely a number
    const counted = i => this.fast ? leaves(i) : i.uses.some(u => u.op === 'setelem' && u.a[2] === i && this.spans.has(u) || u.op === 'bin' && /^([-/%]|\*\*?)$/.test(u.x));
    // stores with only this between them can be done together
    const pure = i => !leaves(i) && (i.op === 'const' || i.op === 'refine' || (i.op === 'bin' || i.op === 'un' || i.op === 'toprim') && i.a.every(x => isNumber(this.av(x))));
    for (const b of this.c.ssa.blocks) {
      if (!this.v.reach[b.id] || this.views.has(b)) continue;
      const runs = [];
      let run = new Map(), all = [], n = 0;
      const read = new Map(), same = new Map();
      // a variable read again is the same list until something can set it
      const baseOf = v => { while (v.op === 'refine' || v.op === 'tdz') v = v.a[0]; return same.get(v) ?? v; };
      const end = () => {
        const place = new Map(all.map((i, n) => [ i, n ])), long = [ ...run.values() ].filter(s => s.of.length > 1);
        // one alone between those of another list has to tell when it ran something
        const amid = n => long.some(s => place.get(s.of[0]) < n && n < place.get(s.of.at(-1)));
        for (const s of run.values()) if (s.of.length > 1 || amid(place.get(s.of[0]))) for (const i of s.of) (this.spans ??= new Map()).set(i, s);
        if (run.size) { runs.push([ run, all, place ]); run = new Map(); all = []; }
      };
      for (const i of b.ins) {
        if (i.op === 'getvar') {
          const key = `${i.x.id} ${i.a[0].id}`;
          if (read.has(key)) same.set(i, read.get(key)); else read.set(key, i);
        } else if (i.op === 'setvar' || i.op === 'call') read.clear();
        if ((i.op === 'getelem' || i.op === 'setelem') && this.av(i.a[0]) instanceof AV && listed(i)) {
          const base = baseOf(i.a[0]);
          let s = run.get(base);
          if (!s) run.set(base, s = { run, all, of: [], p: `s${b.id}_${base.id}_${n++}`, size: 0, fixed: false, sure: false, numbers: null, loaded: null });
          s.of.push(i);
          all.push(i);
          s.size = Math.max(s.size, at(i) + 1);
          if (i.op === 'setelem') s.fixed = true;
        } else if (!still(i)) { end(); read.clear(); }
      }
      end();
      for (const [ run, all, place ] of runs) {
        const hopes = new Map(), hoped = v => [ ...hopes.values() ].some(l => l.has(v));
        for (const s of run.values()) if (s.of.length > 1) hopes.set(s, new Set(s.of.filter(i => i.op === 'getelem' && counted(i))));
        // any of the lists can be this one: what was tested to be a number is one until something else is stored. what was read
        // as a number after the test is one too, or this list was shut
        const number = (v, s) => isNumber(this.av(v)) || place.get(v) >= place.get(s.of[0]) && hoped(v);
        for (let again = true; again;) {
          again = false;
          for (const [ s, l ] of hopes) if (l.size) {
            const [ first ] = l, end = all.findIndex((i, n) => n > place.get(first) && i.op === 'setelem' && !number(i.a[2], s));
            if (end !== -1) for (const i of l) if (place.get(i) > end) { l.delete(i); again = true; }
          }
        }
        for (const [ s, of ] of hopes) if (of.size > 1) {
          const [ first ] = of;
          s.numbers = { of, first, at: [ ...new Set([ ...of ].map(at)) ].sort((x, y) => x - y) };
          // taken where they are tested, unless something can be stored before they are read
          if (this.fast) { s.loaded = new Set(); for (let k = place.get(first); k < all.length && leaves(all[k]); k++) if (of.has(all[k])) s.loaded.add(all[k]); }
        }
      }
      let group = null;
      const close = () => { if (group?.length > 1) for (const i of group) (this.puts ??= new Map()).set(i, group); group = null; };
      if (this.spans) for (const i of b.ins) {
        const s = i.op === 'setelem' ? this.spans.get(i) : null;
        if (s) {
          if (group && this.spans.get(group[0]) !== s) close();
          (group ??= []).push(i);
        } else if (this.v.vals[i.id] && !pure(i)) close();
      }
      close();
    }
  };
  // fields and methods of an object of an unknown kind: where its shape has those a function uses is looked up once, and
  // again after what could have changed it
  const LOOK = 96;
  B.findLooks = function (still) {
    const { fn, ssa } = this.c;
    if (fn.program || fn.async || fn.generator || isWrapper(this.c) || this.once() || !this.link.site(this.f)) return;
    // what gets text added is a text, which isn't kept where a lookup finds it
    const isText = i => !this.av(i).o.length && this.av(i).f === S;
    const same = new Map(), sameAs = (key, v) => { if (!same.has(key)) same.set(key, { op: v.op, all: true }); return same.get(key); };
    // read again, this and a constant are the same object
    const rootOf = v => {
      while (v.op === 'refine' || v.op === 'tdz') v = v.a[0];
      return v.op === 'this' ? sameAs('this', v) : v.op === 'getvar' && v.x.kind === 'const' && v.a[0].b === ssa.blocks[0] ? sameAs(`${v.x.id} ${v.a[0].id}`, v) : v;
    };
    const asks = i => {
      if (i.op === 'callm' ? !this.link.definesKey(i.x.key) || i.x.key in Object.prototype : i.op === 'getprop' ? !this.used.has(i) || this.known(i) : i.op !== 'setprop') return false;
      const o = this.av(i.a[0]), k = i.op === 'callm' ? i.x.key : i.x, added = this.c.appends?.get(i), grows = added?.general ? this.appendOf(i) : added;
      return o instanceof AV && (i.op === 'callm' ? o.f & O : loosely(o, 'object')) && !(grows && mixed(o)) && typeof k === 'string' && k !== 'length' && k !== '__proto__' && k !== 'constructor' && !isPrivate(k) && !isSymbolName(k) &&
        String(Number(k)) !== k && hashOf(k) !== null && (!grows || grows.general && !isText(grows.sum.a[1])) && !(i.op === 'setprop' && fn.constructs && rootOf(i.a[0]).op === 'this');
    };
    const all = new Map(), at = new Map();
    for (const i of ssa.instrs) if (this.v.reach[i.b.id] && asks(i)) {
      const base = rootOf(i.a[0]);
      if (this.isConst(i.a[0])) continue;
      if (!all.has(base)) all.set(base, new Map());
      // what a class is known to have doesn't need the rest
      const p = this.guessOf(base), guess = p && this.guessable(p, i) ? p : null, own = all.get(base);
      let l = own.get(guess);
      if (!l) own.set(guess, l = { base, guess, of: [], reads: new Set(), writes: new Set(), methods: new Set(), accessors: new Set() });
      l.of.push(i);
      if (i.op === 'callm') l.methods.add(i.x.key); else {
        (i.op === 'getprop' ? l.reads : l.writes).add(i.x);
        if (this.a.accessorsNamed(i.op === 'getprop' ? 'get' : 'set', i.x).length) l.accessors.add(i.x);
      }
    }
    const size = l => l.reads.size + l.writes.size + l.methods.size + l.accessors.size;
    const looks = [ ...all.values() ].flatMap(x => [ ...x.values() ]).filter(l => l.guess || (l.of.length > 1 || l.methods.size && (this.near() || this.repeats(l.of[0]))) && size(l) <= LOOK);
    if (!looks.length) return;
    looks.forEach((l, n) => { l.n = n; for (const i of l.of) at.set(i, l); });
    const bases = Map.groupBy(looks, l => l.base), { blocks } = ssa, live = b => this.v.reach[b.id];
    // 0: not looked up, 1: can have changed since, 2: as it was
    const none = new Set([ blocks[0] ]), quiet = new Map(), before = new Map();
    // what a conversion runs is followed by another look, see relooks
    const calm = i => { let r = quiet.get(i); if (r === undefined) quiet.set(i, r = i.op === 'toprim' || still(i)); return r; };
    for (const b of blocks) if (b.last()?.op === 'trypush') none.add(b.succs[1]);
    const into = new Map(blocks.map(b => [ b, looks.map(() => none.has(b) ? 0 : 2) ])), out = new Map();
    const through = (b, s, note) => {
      s = [ ...s ];
      for (const i of b.ins) {
        const own = bases.get(i), l = at.get(i);
        if (l) { if (note) before.set(i, [ ...s ]); s[l.n] = 2; }
        if (l ? i.op === 'callm' : !calm(i)) s = s.map(x => Math.min(x, 1));
        if (own) for (const x of own) s[x.n] = 0;
      }
      return s;
    };
    for (let again = true; again;) {
      again = false;
      for (const b of blocks) if (live(b)) {
        const s = into.get(b);
        if (!none.has(b)) for (const p of b.preds) if (live(p) && out.has(p)) out.get(p).forEach((x, n) => { if (x < s[n]) s[n] = x; });
        const o = through(b, s);
        if (!out.has(b) || o.some((x, n) => x !== out.get(b)[n])) { out.set(b, o); again = true; }
      }
    }
    for (const b of blocks) if (live(b)) through(b, into.get(b), true);
    // where what is known is used later without looking again
    const need = new Map(blocks.map(b => [ b, looks.map(() => false) ]));
    this.looks = new Map();
    this.relooks = new Map();
    const back = (b, note) => {
      let w = looks.map((_, n) => b.succs.some(s => live(s) && need.get(s)[n]));
      for (let k = b.ins.length - 1; k >= 0; k--) {
        const i = b.ins[k], l = at.get(i), own = bases.get(i);
        if (own) for (const x of own) w[x.n] = false;
        if (l) {
          if (i.op === 'callm') w = w.map(() => false);
          if (note) this.looks.set(i, { l, state: before.get(i)[l.n], keep: looks.filter((_, n) => w[n]) });
          w[l.n] = before.get(i)[l.n] === 2;
        } else if (!calm(i)) w = w.map(() => false);
          else if (note && i.op === 'toprim' && !plain(this.av(i.a[0]))) this.relooks.set(i, looks.filter((_, n) => w[n]));
      }
      return w;
    };
    for (let again = true; again;) {
      again = false;
      for (const b of blocks.toReversed()) if (live(b)) { const w = back(b); if (w.some((x, n) => x !== need.get(b)[n])) { need.set(b, w); again = true; } }
    }
    for (const b of blocks) if (live(b)) back(b, true);
    this.link.include('__Porffor_object_dataSlot');
    this.link.include('__Porffor_object_holder');
    const vars = this.moreVars ??= new Map();
    for (const l of looks) {
      l.keys = [ ...[ ...l.reads ].map(k => 'r' + k), ...[ ...l.writes ].map(k => 'w' + k), ...[ ...l.methods ].map(k => 'm' + k), ...[ ...l.accessors ].map(k => 'a' + k) ];
      l.fields = l.reads.size + l.writes.size;
      if (l.guess) l.guess.used = true;
      // one that is alone goes the usual way when it isn't of the class
      if (!l.guess || l.of.length > 1 && size(l) <= LOOK) l.site = this.link.look(this.f).text;
      l.table = l.site && `static const u32 lk${l.n}[] = { ${[ l.site, l.fields, l.reads.size, l.methods.size, l.accessors.size, ...l.keys.flatMap(k => [ `(u32)${this.pointerOf(this.em.constV(k.slice(1)))}`, `${hashOf(k.slice(1))}u` ]) ].join(', ')} };`;
      vars.set(`lo${l.n}`, 'u32').set(`le${l.n}`, 'const u8 *').set(`lv${l.n}`, 'u8 *');
    }
  };
  B.lookUp = function (l, of = null) {
    if (l.guess) return this.lookUpGuess(l, of);
    const { n, site } = l, shape = `*(const u16*)(MEM + lo${n} + 6u)`;
    if (of) {
      const o = this.jv(this.val(of)), x = /^\w+$/.test(o) ? o : this.temp('jsval', o);
      this.line(`lo${n} = ${x}.type == ${TYPES.object} ? (u32)${x}.val : 0u;`);
      this.line(`le${n} = porf_looks + *(const u32*)(MEM + ${site} + 40u);`);
    }
    this.line(`if (UNLIKELY(*(const u32*)le${n} != ${shape})) { le${n} = porf_look_other(lo${n}, lk${n}); if (le${n} == porf_looks) lo${n} = 0u; }`);
    if (l.fields) this.line(`lv${n} = MEM + *(const u32*)(MEM + lo${n} + 12u);`);
  };
  // of: also what the lookup doesn't have
  const placeOf = (l, k) => 12 + l.fields * 4 + (l.keys.indexOf(k) - l.fields) * 8;
  B.lookedMethod = function (l, k, of = null) {
    const f = this.temp('jsval', `${l.guess ? `le${l.n} == NULL ? JV_UNDEFINED : ` : ''}porf_look_method(le${l.n} + ${placeOf(l, 'm' + k)}, lo${l.n})`);
    if (of) {
      this.line(`if (UNLIKELY(${f}.type != ${TYPES.function})) {`);
      this.line(`${f} = ${this.jv(this.seldom(() => this.getAny(of, k)))};`);
      this.line('}');
    }
    return { av: ANY, rep: 'jv', code: f };
  };
  B.lookAgain = function (looks) {
    for (const l of looks) if (l.guess) this.guessAgain(l);
    for (const { n, guess } of looks) if (!guess) this.line(`{ const porf_looked now = porf_look_still(le${n}, lo${n}, lk${n}); le${n} = now.e; lv${n} = now.v; }`);
  };
  B.notLooked = function ({ n }) { this.line(`lo${n} = 0u; le${n} = porf_looks; lv${n} = MEM;`); };
  B.looked = function (i, look, usual) {
    const o = this.val(i.a[0]), grown = i.op === 'getprop' ? null : this.appendOf(i)?.sum;
    const v = i.op === 'getprop' ? null : this.hold(grown ? { av: this.av(grown), rep: 'box', code: 'v' + grown.id } : this.val(i.a[1]));
    if (!mixed(o.av)) return this.lookedIn(i, look, v, grown, usual);
    if (look.state === 0) this.notLooked(look.l);
    this.split(o, o => {
      usual(v ?? undefined, o);
      if (this.accessible(o.av, i.x)) this.lookAgain(look.keep);
    }, o => this.lookedIn(i, look, v, grown, v => usual(v, this.receiver(i, o))));
  };
  B.lookedIn = function (i, { l, state, keep }, v, grown, usual) {
    const { n } = l, read = i.op === 'getprop', k = l.keys.indexOf((read ? 'r' : 'w') + i.x);
    if (state < 2) this.lookUp(l, state === 0 ? i.a[0] : null);
    if (l.guess && this.placeIn(l.guess, i.x, !read) === -1) return this.throughAccessor(i, l, k, keep, v, grown, usual);
    if (l.guess) {
      const [ value, type ] = this.guessed(l, i.x);
      this.line(`if (LIKELY(le${n} == NULL${grown ? ` && !ISROPE(v${grown.id})` : ''})) {`);
      if (read) this.assign(i, { av: this.full(i), rep: 'jv', code: `porf_box(${value}, ${type})` });
      else this.line(`${value} = ${v.code}.val; ${type} = (u8)${v.code}.type;\nif (porf_gc_type_can_reference((i32)${v.code}.type)) porf_gc_card_inline(lo${n});`);
      if (!l.table || grown) {
        this.line(l.table ? `} else if (le${n} == NULL) {` : '} else {');
        if (read && this.fast && this.v.checks.has(i)) this.line(this.exit(i));
        else { this.seldom(() => usual(v)); this.lookAgain(keep); }
        if (!l.table) return this.line('}');
      }
      this.line('} else {');
      this.lookedAt(i, l, k, keep, v, grown, usual);
      return this.line('}');
    }
    this.lookedAt(i, l, k, keep, v, grown, usual);
  };
  // a field of an object of a known class that is got or set by a function it inherits
  B.throughAccessor = function (i, l, k, keep, v, grown, usual) {
    const read = i.op === 'getprop', d = this.em.directly(l.guess, i.x, read ? 'get' : 'set'), field = read ? this.onlyReads(l.guess, d) : null;
    const other = () => { if (read && this.fast && this.v.checks.has(i)) return this.line(this.exit(i)); this.seldom(() => usual(v)); this.lookAgain(keep); };
    const o = field === null ? this.hold(this.val(i.a[0])) : null;
    this.line(`if (LIKELY(${this.stillSo(l, i.x, d)}${grown ? ` && !ISROPE(v${grown.id})` : ''})) {`);
    if (field !== null) {
      const [ value, type ] = this.guessed(l, field);
      this.assign(i, { av: this.full(i), rep: 'jv', code: `porf_box(${value}, ${type})` });
    } else {
      const out = this.temp('jsval', 'JV_UNDEFINED');
      this.direct(l, d, o, read ? [] : [ v ], out);
      if (read) this.assign(i, { av: this.full(i), rep: 'jv', code: out });
      this.lookAgain(keep);
    }
    if (l.table && !grown) {
      this.line(`} else if (le${l.n} != NULL) {`);
      this.lookedAt(i, l, k, keep, v, grown, usual);
    }
    this.line('} else {');
    other();
    this.line('}');
  };
  B.lookedAt = function (i, l, k, keep, v, grown, usual) {
    const { n } = l, read = i.op === 'getprop';
    const at = this.temp('u32', `*(const u16*)(le${n} + ${12 + k * 4})`), type = `lv${n}[*(const u16*)(le${n} + ${14 + k * 4})]`;
    const leave = read && this.fast && this.v.checks.has(i);
    this.line(leave ? `if (UNLIKELY(${at} < 2)) ${this.exit(i)}` : `if (LIKELY(${at} > 1${grown ? ` && !ISROPE(v${grown.id})` : ''})) {`);
    if (read) this.assign(i, { av: this.full(i), rep: 'jv', code: `porf_box(*(const f64*)(lv${n} + ${at}), ${type})` });
    else {
      this.line(`*(f64*)(lv${n} + ${at}) = ${v.code}.val; ${type} = (u8)${v.code}.type;`);
      this.line(`if (porf_gc_type_can_reference((i32)${v.code}.type)) porf_gc_card_inline(lo${n});`);
    }
    if (leave) return;
    if (read) {
      this.line(`} else if (${at} == 1) {`);
      this.assign(i, this.em.constV(undefined));
    }
    this.line('} else {');
    if (l.accessors.has(i.x)) {
      const f = this.temp('u32', `${grown ? `ISROPE(v${grown.id}) ? 0u : ` : ''}porf_look_accessor(le${n}, ${placeOf(l, 'a' + i.x)}, lo${n}, ${read ? 0 : 4})`), o = this.hold(this.val(i.a[0]));
      this.line(`if (${f} != 0u) {`);
      const r = this.callFound({ av: ANY, rep: 'jv', code: `porf_box((double)${f}, ${TYPES.function})` }, i.x, o, read ? [] : [ v ], ANY, i.a[0], read ? 'get' : 'set');
      if (read) this.assign(i, { ...r, av: this.full(i) }); else this.line(`(void)${this.jv(r)};`);
      this.line('} else {');
    }
    this.seldom(() => usual(v));
    if (l.accessors.has(i.x)) this.line('}');
    this.lookAgain(keep);
    this.line('}');
  };
  B.openSpan = function (i, s) {
    if (s.of[0] !== i) return;
    const l = this.jv(this.val(i.a[0])), at = /^\w+$/.test(l) ? l : this.temp('jsval', l);
    (this.moreVars ??= new Map()).set(s.p, 'u32');
    this.line(`${s.p} = ${at}.type == ${TYPES.array}${s.fixed ? ` && !porf_arr_fixed((u32)${at}.val)` : ''} ? arr_span((u32)${at}.val, ${s.size}) : 0;`);
  };
  // the usual way can run anything, which can change the lists
  B.shutSpans = function (i, s) {
    const now = s.all.indexOf(i), l = [ ...s.run.values() ].filter(x => x.of.length > 1 && s.all.indexOf(x.of[0]) <= now && s.all.indexOf(x.of.at(-1)) > now);
    if (l.length) this.line(l.map(x => x.p + ' = ').join('') + '0;');
  };
  // two at a time
  const paired = at => { const l = []; for (const k of at) { const p = l.at(-1); if (p?.length === 1 && p[0] === k - 1) p.push(k); else l.push([ k ]); } return l; };
  const together = l => { while (l.length > 1) l.push(`span_both(${l.shift()}, ${l.shift()})`); return `span_ok(${l[0]})`; };
  B.spanGet = function (i, s) {
    this.openSpan(i, s);
    const v = this.val(i.a[0]);
    if (!mixed(v.av)) return this.spanRead(i, s, () => this.elementOf(i, null));
    this.split(v, o => {
      this.anyelem(i, o);
      if (this.restored(i)) { this.moreVars.set('w' + i.id, 'u64'); this.line(`w${i.id} = ${this.em.conv(this.val(i), 'box')};`); }
    }, o => this.spanRead(i, s, () => this.anyelem(i, this.receiver(i, o))));
  };
  B.restored = function (i) { return !(this.fast && this.v.checks.has(i)) && i.uses.some(u => u.op === 'setelem' && u.a[2] === i && this.spans.has(u)); };
  B.spanRead = function (i, s, usual) {
    const at = indexAt(this, i) * 8, vars = this.moreVars ??= new Map(), leave = this.fast && this.v.checks.has(i), counted = s.numbers?.of.has(i);
    if (s.numbers?.first === i) {
      const l = paired(s.numbers.at), not = `${s.p} == 0 || !${together(l.map((_, n) => 'q' + n))}`;
      this.line(l.map((x, n) => `const span2 q${n} = span_${x.length > 1 ? 'two' : 'one'}(${s.p} + ${x[0] * 8});`).join(' '));
      this.line(`if (UNLIKELY(${not})) ${leave ? this.exit(i) : `${s.p} = 0;`}`);
      if (leave) for (const x of s.loaded) {
        const k = indexAt(this, x), n = l.findIndex(p => p.includes(k));
        vars.set('sn' + x.id, 'double');
        this.line(`sn${x.id} = SPAN_${l[n][0] === k ? 'A' : 'B'}(q${n});`);
      }
      s.sure = true;
    }
    if (leave && counted) {
      if (!s.sure) this.line(`if (UNLIKELY(${s.p} == 0)) ${this.exit(i)}`);
      s.sure = true;
      return this.assign(i, { av: NUMBER, rep: 'f64', code: s.loaded.has(i) ? 'sn' + i.id : `UD(*(const u64*)(MEM + ${s.p} + ${at}))` });
    }
    if (leave) {
      const x = this.temp('u64', `span_get(${s.p}, ${at})`);
      this.line(`if (UNLIKELY(x == 0 || !ISNUM(x))) ${this.exit(i)}`.replaceAll(/\bx\b/g, x));
      return this.assign(i, { av: NUMBER, rep: 'f64', code: `UD(${x})` });
    }
    const moved = this.restored(i), x = this.temp('u64', counted ? `span_get(${s.p}, ${at})` : `span_any(${s.p}, ${at})`);
    if (moved) { vars.set('w' + i.id, 'u64'); this.line(`w${i.id} = ${x};`); }
    this.line(`if (LIKELY(${counted ? s.p : x} != 0)) {`);
    this.assign(i, counted ? { av: NUMBER, rep: 'f64', code: `UD(${x})` } : { av: this.full(i), rep: 'box', code: x });
    this.line('} else {');
    this.seldom(usual);
    if (moved) this.line(`w${i.id} = ${this.em.conv(this.val(i), 'box')};`);
    this.shutSpans(i, s);
    this.line('}');
    for (const x of s.run.values()) x.sure = false;
  };
  B.spanSet = function (i, s) {
    this.openSpan(i, s);
    const group = this.puts?.get(i), l = group ?? [ i ], v = this.val(i.a[0]);
    if (i !== l.at(-1)) return;
    if (!mixed(v.av)) return this.spanStore(i, s, group, l, x => this.anysetelem(x));
    // each store's own classes: the same list can be told apart further between them
    const of = (x, o, typed) => { const av = this.av(x.a[0]); return { ...o, av: withFlags(av, typed ? 0 : -1, av.o.filter(c => isTyped(c) === typed)) }; };
    this.split(v, o => { for (const x of l) this.anysetelem(x, of(x, o, true)); }, o => this.spanStore(i, s, group, l, x => this.anysetelem(x, this.receiver(x, of(x, o, false)))));
  };
  B.spanStore = function (i, s, group, l, usual) {
    // read as a number while this list was open too
    const moved = v => this.moreVars?.has('w' + v.id), counted = v => moved(v) && !mixed(this.av(v.a[0])) && this.spans.get(v).numbers?.of.has(v) && s.all.indexOf(v) > s.all.indexOf(s.of[0]);
    if (group) {
      // of several to one place the last
      const numbers = l.every(x => isNumber(this.av(x.a[2]))), of = new Map(l.map(x => [ indexAt(this, x), x.a[2] ]));
      const to = new Map([ ...of ].map(([ k, x ]) => [ k, numbers ? this.f64(this.val(x)) : moved(x) ? 'w' + x.id : this.em.conv(this.val(x), 'box') ]));
      const at = [ ...to.keys() ].sort((x, y) => x - y), pairs = paired(at);
      if (numbers) {
        this.line(pairs.map(([ k, next ], n) => `const span2 q${n} = span_pair(${to.get(k)}, ${next ? to.get(next) : '0.0'});`).join(' '));
        this.line(`if (LIKELY(${s.p} != 0 && ${together(pairs.map((_, n) => 'q' + n))})) {`);
        this.line(pairs.map(([ k, next ], n) => `span_put${next ? '2' : '1'}(${s.p} + ${k * 8}, q${n});`).join(' '));
      } else {
        this.line(`if (LIKELY(${s.p} != 0)) {`);
        for (const k of at) this.line(counted(of.get(k)) ? `*(u64*)(MEM + ${s.p} + ${k * 8}) = ${to.get(k)};` : `span_set(${s.p} + ${k * 8}, ${to.get(k)});`);
        const any = at.filter(k => !counted(of.get(k)) && !isNumber(this.av(of.get(k)))).map(k => to.get(k)).filter(x => !/^\(?0x|^NULL_B$|^UNDEF/.test(x));
        if (any.length) this.line(`if (!(${any.map(x => `ISNUM(${x})`).join(' && ')})) span_cards((u32)${this.em.conv(this.val(i.a[0]), 'box')}, ${s.p}, ${s.p} + ${at[0] * 8}, ${s.p} + ${at.at(-1) * 8});`);
      }
    } else {
      const of = i.a[2], v = this.val(of), number = isNumber(v.av), raw = moved(of), at = `${s.p} + ${indexAt(this, i) * 8}`;
      const known = number || counted(of);
      const x = this.temp('u64', number ? `span_num(${this.f64(v)})` : raw ? 'w' + of.id : this.em.conv(v, 'box'));
      this.line(`if (LIKELY(${s.p} != 0)) {`);
      this.line(known ? `*(u64*)(MEM + ${at}) = ${x};` : `span_put((u32)${this.em.conv(this.val(i.a[0]), 'box')}, ${s.p}, ${at}, ${x});`);
    }
    this.line('} else {');
    this.seldom(() => { for (const x of l) usual(x); });
    this.shutSpans(i, s);
    this.line('}');
    for (const x of s.run.values()) x.sure = false;
  };
  // code for what rarely happens is short
  B.seldom = function (f) { const was = this.rare; this.rare = true; try { return f(); } finally { this.rare = was; } };
  E.elemAt = function () {
    return this.helper('#elem_at', [ { name: '#o', type: C.u64 }, { name: '#k', type: C.f64 } ], C.u64, b => {
      b.line(`const i64 i = d2idx(tk); const u64 x = (to >> 43) == (${ARRAY_B} >> 43) ? arr_stored((u32)to, (u64)i) : 0; if (LIKELY(x != 0)) return x;`);
      b.line('double d; if (ISBUFFER(to) && typed_elem(to, (u64)i, &d)) return BDC(d);');
      b.line(`return ${b.em.conv(b.getAny({ av: ANY, rep: 'box', code: 'to' }, { av: NUMBER, rep: 'f64', code: 'tk' }), 'box')};`);
    });
  };
  B.otherElem = function (i, o, k) {
    const number = !(k.av.f & ~(NUM | NZ)) && !k.av.o.length && k.rep !== 'box', node = number ? { type: 'Value', v: { av: this.full(i), rep: 'box', code: `${this.em.elemAt()}(${this.em.conv(o, 'box')}, ${this.f64(k)})`, effect: true, done: true } } : memberAt(this.operand(o), this.operand(k)), hidden = this.a.unasked().filter(c => !this.full(i).o.includes(c));
    const over = this.over(i);
    if (!hidden.length && !over.of || !this.used.has(i) || this.known(i)) return number && (!this.used.has(i) || this.known(i)) ? this.line(`(void)${node.v.code};`) : this.give(i, node);
    const r = this.gen(node, this.full(i)), b = this.temp('u64', over(this.em.conv(r, 'box')));
    if (!hidden.length) return this.assign(i, { ...r, rep: 'box', code: b });
    // nothing says the program makes such a name, calling the result says so
    const text = 'Function on a builtin object was looked up by a name made at runtime';
    const swap = this.full(i).f & O || this.full(i).o.some(c => c.native === '*');
    this.line(`if (UNLIKELY(ISTYPED(${b})) && (${[ ...new Set(hidden.map(c => c.cid ?? 0)) ].map(c => `CID((u32)${b}) == ${c}`).join(' || ')})) ${swap ? `${b} = ${FUNC_B} | \x01R${this.em.unlisted(text).index}\x01;` : this.throwText('TypeError', text)}`);
    this.assign(i, { ...r, rep: 'box', code: b });
  };
  B.genericSet = function (i, o, key, v) {
    if (isPrivate(key) && this.link.proxies()) return this.byProxy(o, o => this.builtinVoid('__Porffor_private_store', [ o, this.em.constV(key), v ]),
      o => this.genVoid({ type: 'AssignmentExpression', operator: '=', left: member(this.operand(o), key), right: this.operand(v) }));
    const at = this.operand(o), base = at.type === 'Value' || at.type === 'Identifier' && at.name === 'globalThis' ? at : { type: 'Value', v: { ...this.gen(at), av: OBJECT, type: typeOfAV(o.av) } };
    this.genVoid({ type: 'AssignmentExpression', operator: '=', left: member(base, key), right: this.operand(v) });
  };
  B.genericSetElem = function (i, o, k, v) {
    const name = nameOf(k);
    if (name !== null) return this.genericSet(i, o, name, v);
    this.genVoid({ type: 'AssignmentExpression', operator: '=', left: memberAt(this.operand(o), this.operand(k)), right: this.operand(v) });
  };
  B.methodOf = function (o, key, av) { return this.gen(member(this.operand(o), key), av); };
  B.genericMethod = function (i, o, key, args, done) {
    const of = this.a.expected(this.c, i, args.map(x => x.av)), look = this.looks?.get(i);
    const lookUp = () => { if (look && look.state < 2) this.lookUp(look.l, look.state === 0 ? i.a[0] : null); };
    if (!of) {
      this.looking = look ? { l: look.l, on: i.a[0], lookUp } : null;
      this.finishCall(i, callOf(member(this.operand(o), key), this.operands(args)), done);
      if (this.looking) { lookUp(); this.looking = null; }
      return;
    }
    lookUp();
    const self = this.hold(o);
    let f = look ? this.lookedMethod(look.l, key, self) : this.getAny(self, key);
    f = this.expect(f, of, key);
    this.finishCall(i, callOf(this.operand(f), this.operands(args), this.operand(self)), done);
  };
  B.refusal = function (text) { return `{ porf_refused(${this.link.message(text)}, ${TYPES.bytestring}); ${this.throwText('TypeError', text)} }`; };
  // others were not told what kind of objects they get
  B.expect = function (f, of, key) {
    const { code } = f = this.hold(f), at = `*(const u32*)(MEM + (u32)${code}.val)`, id = x => `\x01I${this.em.genericOf(x).index}\x01`;
    const not = this.refusal(`The method ${key} was given to an object by a name made at runtime, build with --no-names`);
    // nobody knows what a proxy calls
    if (this.link.proxies()) this.line(`if (UNLIKELY(${code}.type == ${TYPES.proxy})) ${not}`);
    if (of.length < 2) this.line(`if (JISFUNC(${code})${of.length ? ` && UNLIKELY(${at} != ${id(of[0])})` : ''}) ${not}`);
      else this.line(`if (JISFUNC(${code})) { static u32 last = ~0u; const u32 x = ${at}; if (UNLIKELY(x != last)) { const u32 of[] = { ${of.map(id).join(', ')} }; if (!one_of(x, of, ${of.length})) ${not} last = x; } }`);
    return f;
  };
  B.finishCall = function (i, node, done) {
    if (this.used.has(i) && !this.known(i)) done(this.gen(node, this.full(i))); else this.genVoid(node);
  };
  B.genericNative = function (i, name, thisv, args, isNew, done) {
    const o = this.em.nativeObject(name);
    const callee = this.em.realmNode(o);
    if (isNew) return this.finishCall(i, { type: 'NewExpression', callee, arguments: this.operands(args) }, done);
    if (name.startsWith('__Porffor_AsyncLocalStorage.prototype.') && thisv.av.o.length && !thisv.av.f) return this.finishCall(i, callOf(ident(libraryName(name)), this.operands(args), this.operand(thisv)), done);
    if (i.op === 'callm' && thisv && !thisv.av.o.some(isTyped) && name.endsWith('.prototype.' + i.x.key)) return this.finishCall(i, callOf(member(this.operand(thisv), i.x.key), this.operands(args)), done);
    if (callee.type === 'MemberExpression' && !/\.prototype\./.test(name)) {
      const owner = this.a.realm.globals.get(name.slice(0, name.indexOf('.')));
      const own = !thisv || (thisv.av.f ? !/^(?:Promise|\w+Array)\./.test(name) : thisv.av.o.every(x => x.realm && (x.kind !== 'native' || x.single === owner)));
      return this.finishCall(i, callOf(own ? callee : this.operand(this.gen(callee)), this.operands(args), own ? undefined : this.operand(thisv)), done);
    }
    if (callee.type !== 'MemberExpression') return this.finishCall(i, callOf(callee, this.operands(args), name.includes('.prototype.') && thisv ? this.operand(thisv) : undefined), done);
    if (/^Object\.prototype\.\w+$/.test(name) && this.link.isName(libraryName(name))) return this.finishCall(i, callOf(ident(libraryName(name)), this.operands(args), this.operand(thisv)), done);
    const own = this.builtinName(callee), f = own ? ident(own) : callee;
    this.finishCall(i, callOf(own ? f : this.operand(this.gen(f)), this.operands(args), this.operand(thisv)), done);
  };
  E.hostType = hostType;
  E.replacements = function () {
    const { realm } = this.a;
    const look = (o, path) => {
      for (const f of this.a.byObj.get(o)?.fields.values() ?? []) {
        const x = o.props.get(f.name), k = constOf(f.av);
        if (!f.exists || !/^\w+$/.test(f.name) || x && !x.get && !x.set && (x.v instanceof HObj ? f.av.o.length === 1 && !f.av.f && this.a.avOf(x.v).o[0] === f.av.o[0] : typeof x.v === 'symbol' ? f.av.sym === x.v : k && Object.is(k.v, x.v))) continue;
        this.link.replace(`${path}_${f.name}`);
      }
    };
    for (const [ name, o ] of realm.globals) if (o instanceof HObj) {
      look(o, '__' + name);
      const p = name === 'Function' ? realm.FunctionPrototype : realm[name + 'Prototype'];
      if (p) look(p, `__${name}_prototype`);
    }
  };
  E.nativeObject = function (name) { return this.a.realm.functions.get(name) ?? this.a.realm.FunctionPrototype; };
  B.callAny = function (i, f, thisv, args, done, opts) {
    this.split(f, f => {
      const fns = f.av.o.filter(x => x.kind === 'func');
      if (fns.length < f.av.o.length) this.line(`if (${f.av.o.filter(x => x.kind !== 'func').map(c => `CID(${f.code}) == ${c.cid}`).join(' || ')}) ${this.throwText('TypeError', 'value is not a function')}`);
      if (fns.length) this.dispatch(fns, f.code, c => ({ text: String(c.id), v: c }), c => this.callTarget(i, c, { ...f, av: objOf(c, c.single) }, thisv, args, done, opts));
    }, f => {
      if (!(f.av.f & O) && !f.av.o.length) return this.line(this.throwText('TypeError', 'value is not a function'));
      const of = opts?.list ? null : this.a.expected(this.c, i, args.map(x => x.av));
      if (of) f = this.expect(f, of, i.x.key);
      this.finishCall(i, callOf(this.operand(f), opts?.list ? this.spreadOf(opts.list) : this.operands(args), this.operand(thisv)), done);
    });
  };
  B.spreadOf = function (list) {
    const typed = list.av.o.length && list.av.o.every(isTyped) && !(list.av.f & O);
    return [ { type: 'SpreadElement', argument: this.operand(typed ? { av: OBJECT, rep: 'box', code: this.listFrom(null, list, 0) } : list) } ];
  };
  B.applied = function (list) {
    if (list.av.f === ARGS || !list.av.f && list.av.o.length && list.av.o.every(isTyped)) return list;
    const x = this.temp('u64', this.em.conv(list, 'box')), a = this.temp('u64', '0'), typed = list.av.o.filter(isTyped);
    if (list.av.f & NIL) this.line(`if (ISNIL(${x})) ${a} = ${this.boxArray([])}; else`);
    if (typed.length) {
      this.line(`if (ISTYPED(${x})) {`);
      this.line(`${a} = ${this.listFrom(null, { av: withFlags(list.av, 0, typed), rep: 'ref', code: `(u32)${x}` }, 0)};`);
      this.line('} else');
    }
    this.line('{');
    this.line(`${a} = ${this.em.conv(this.builtin('__ecma262_CreateListFromArrayLike', [ { av: withFlags(list.av, ~NIL, list.av.o.filter(y => !isTyped(y))), rep: 'box', code: x } ], OBJECT), 'box')};`);
    this.line('}');
    return { av: OBJECT, rep: 'box', code: a, plain: true };
  };
  B.callList = function (i, f, thisv, list, done, opts = {}) {
    const native = f.av.o.find(x => x.kind === 'native');
    // a member expression would be called on its object
    const value = () => { const n = this.operand(f); return n.type === 'MemberExpression' ? this.operand(this.gen(n)) : n; };
    if (list.av.o.every(isTyped) && !(list.av.f & O)) {
      // or with the arguments of the function it is in
      if (native && list.av.f === ARGS && !list.av.o.length) return this.c.argcs ? this.finishCall(i, callOf(value(), this.spreadOf({ av: OBJECT, rep: 'box', code: this.listFrom(null, list, 0) }), this.operand(thisv ?? this.em.constV(undefined))), done) : this.callValue(i, f, thisv ?? this.em.constV(undefined), this.spread(list, f.av), done, opts);
      // apply without a list
      if (native && !list.av.o.length && !(list.av.f & ~NIL)) return this.callValue(i, f, thisv ?? this.em.constV(undefined), [], done, opts);
      if (native && f.av.o.length === 1) {
        const to = thisv?.av, push = native.native === 'Array.prototype.push';
        if (/^(Math\.(max|min)|String\.fromCharCode)$/.test(native.native) || push && to && !(to.f & ~NIL) && to.o.length && to.o.every(x => x.kind === 'array' && isTyped(x))) return this.nativeList(native.native, thisv, list, done);
        if (PRINTS.test(native.native) && list.av.o.length) return this.finishCall(i, callOf(value(), this.spreadOf(this.copied(list)), this.operand(thisv ?? this.em.constV(undefined))), done);
        return this.finishCall(i, callOf(value(), this.spreadOf(list), this.operand(thisv ?? this.em.constV(undefined))), done);
      }
      return this.callValue(i, f, thisv ?? this.em.constV(undefined), [], done, { ...opts, list });
    }
    if (list.plain && f.av.o.some(isTyped)) return this.callValue(i, f, thisv ?? this.em.constV(undefined), [], done, { ...opts, list });
    if (!f.av.o.some(isTyped)) return this.finishCall(i, callOf(value(), this.spreadOf(list), this.operand(thisv ?? this.em.constV(undefined))), done);
    this.split(list, l => this.callList(i, f, thisv, l, done, opts), l => {
      const code = this.temp('u64', this.gen({ type: 'ArrayExpression', elements: this.spreadOf(l) }).code);
      this.callValue(i, f, thisv ?? this.em.constV(undefined), [], done, { ...opts, list: { av: OBJECT, rep: 'box', code, plain: true } });
    });
  };
  B.nativeList = function (name, thisv, list, done) {
    const c = this.arrays(list.av), a = this.em.conv(list, 'ref'), g = this.layout.group(c[0].elem), rep = this.layout.repOf(g);
    const at = k => ({ av: c.reduce((r, x) => join(r, x.elem.av), c[0].elem.av), rep, code: `M(G${g.id}, ELS(${a}), 8 + ${k} * ${SIZE[rep]})` });
    const n = 'x' + this.temps++;
    if (name === 'Array.prototype.push') {
      const to = this.em.conv(thisv, 'ref'), own = this.arrays(thisv.av);
      if (this.em.rep(own[0].elem) === rep) this.line(`arr_append(${to}, ${a}, ${KIND[rep]}, 0);`);
        else {
          this.line(`for (u32 ${n} = 0, all = LEN(${a}); ${n} < all; ${n}++) {`);
          this.putelem(to, own, `LEN(${to})`, at(n), true);
          this.line('}');
        }
      return done({ av: new AV(I, 0, 2 ** 30), rep: 'i32', code: `(int)LEN(${to})` });
    }
    if (name === 'String.fromCharCode') {
      const s = this.temp('u64', 'EMPTY_B');
      this.line(`for (u32 ${n} = 0; ${n} < LEN(${a}); ${n}++) ${s} = str_cat(${s}, str_char((u16)${this.int32(at(n))}));`);
      return done({ av: STRING, rep: 'box', code: s });
    }
    const r = this.temp('double', name === 'Math.max' ? '-INFINITY' : 'INFINITY');
    this.line(`for (u32 ${n} = 0; ${n} < LEN(${a}); ${n}++) ${r} = js_${name.slice(5)}(${r}, ${this.f64(at(n))});`);
    done({ av: NUMBER, rep: 'f64', code: r });
  };
  B.genericNew = function (i, f, args, done) {
    this.split(f, f => {
      const fns = f.av.o.filter(x => x.kind === 'func' && x.fn.constructs);
      if (fns.length < f.av.o.length) this.line(`if (${f.av.o.filter(x => !fns.includes(x)).map(c => `CID(${f.code}) == ${c.cid}`).join(' || ')}) ${this.throwText('TypeError', 'value is not a constructor')}`);
      if (fns.length) this.dispatch(fns, f.code, c => ({ text: String(c.id), v: c }), c => this.constructWith(i, c, { ...f, av: objOf(c, c.single) }, args, done));
    }, f => this.finishCall(i, { type: 'NewExpression', callee: this.operand(f), arguments: this.operands(args) }, done));
  };
  B.genericThis = function (f) {
    // with room for what constructors give all of them
    const own = new Set(), seen = new Set();
    const visit = c => {
      if (c?.kind !== 'func' || seen.has(c)) return;
      seen.add(c);
      for (const i of this.a.cloneFor(c, ANY, 0, null, true).ssa?.instrs ?? []) if (i.op === 'setprop' && i.a[0].op === 'this') own.add(i.x);
      for (const x of c.fn.cls && c.protoSlot ? c.protoSlot.av.o : []) visit(x);
    };
    for (const x of f.av.o) visit(x);
    const room = num32(Math.min(Math.max(own.size, 4), 64)), site = this.link.site(this.f);
    const of = !(f.av.f & ~TDZ) && f.av.o.length === 1 ? this.a.lookup(f.av.o[0], 'prototype') : null;
    const p = of && isStatic(of) ? this.constSource(of).v : this.gen(member(this.operand(f), 'prototype'));
    if (site) return this.builtin('__Porffor_object_newFrom', [ p, room, site ], OBJECT).code;
    const o = this.builtin('__Porffor_object_new', [ room ], OBJECT);
    this.builtinVoid('__Porffor_object_setPrototype', [ o, p ]);
    return o.code;
  };
  B.genericPrimitive = function (i, v, hint, done) {
    const t = this.temp('jsval', unpacked(this.em.conv(v, 'box'))), x = `porf_pack(${t})`;
    this.line(`if (JMAYOBJECT(${t})) {`);
    this.line(`${t} = porf_unpack(${this.builtin(`__ecma262_ToPrimitive${hint === 'string' ? '_String' : hint === 'number' ? '_Number' : ''}`, hint === 'string' || hint === 'number' ? [ { ...v, rep: 'box', code: x } ] : [ { ...v, rep: 'box', code: x }, this.em.constV(undefined) ], PRIMITIVE).code});`);
    this.refresh(i);
    this.line('}');
    done({ av: PRIMITIVE, rep: 'box', code: x, done: true });
  };
  E.callable = function () {
    return this.helper('#callable', [ { name: '#v', type: C.u64 } ], C.i32, b => {
      const t = b.gen({ type: 'UnaryExpression', operator: 'typeof', prefix: true, argument: b.operand({ av: OBJECT, rep: 'box', code: 'tv' }) }, STRING);
      b.line(`return str_is(${t.code}, 8, 0x6e6f6974636e7566ull);`);
    });
  };
  B.genericThisValue = function (v) { return this.receiverValue(v.av); };
  B.genericReturn = function (v) {
    const code = v.rep === 'x' ? 'JV_UNDEFINED_BITS' : this.em.conv(v, 'box');
    if (!this.c.sig.constructs) return this.line(`return ${unpacked(code)};`);
    this.line(`return tnewtarget.type == 0 ? ${unpacked(code)} : porf_ctor_ret(${unpacked(code)}, tthis);`);
  };
  B.genericGlobal = function (i) {
    const name = i.x.name ?? i.x;
    if (isBot(this.av(i))) return this.line(this.throwText('ReferenceError', `${name} is not defined`));
    if (this.em.main && this.link.signatureOf(name)) return this.assign(i, { av: OBJECT, rep: 'jv', code: this.link.functionValue(name).text });
    if ((this.link.isName(name) || !i.x.typeof && this.a.realm.lacks(name)) && !this.replaced(name)) return this.give(i, ident(name));
    const v = this.gen(member(ident('globalThis'), name));
    if (i.x.typeof) return this.assign(i, { ...v, av: this.av(i) });
    const x = { av: this.av(i), rep: 'box', code: this.temp('u64', this.em.conv(v, 'box')) };
    this.line(`if (UNLIKELY(${x.code} == JV_UNDEFINED_BITS)) {`);
    this.line(`if (!${this.em.conv(this.gen({ type: 'BinaryExpression', operator: 'in', left: literal(name), right: ident('globalThis') }, BOOLEAN), 'b')}) ${this.throwText('ReferenceError', `${name} is not defined`)}`);
    this.line('}');
    this.assign(i, x);
  };

  B.genericObject = function (i) {
    const properties = [];
    for (const k of i.x.keys) properties.push({ type: 'Property', kind: 'init', method: false, shorthand: false, computed: false, key: IDENT.test(k) ? ident(k) : literal(k), value: this.operand(this.val(i.a[properties.length])) });
    this.give(i, { type: 'ObjectExpression', properties });
  };
  B.genericArray = function (i) {
    this.give(i, { type: 'ArrayExpression', elements: i.a.map(x => x.op === 'const' && x.x === HOLE ? null : this.operand(this.val(x))) });
  };
  B.genericRegexp = function (i) { this.give(i, { type: 'Literal', value: i.x.value, raw: i.x.raw, regex: { ...i.x.regex } }); };
  // fresh: always a list of its own
  B.listFrom = function (cls, list, from, fresh = false) {
    if (list.plain) {
      if (!from && !fresh && !(cls && isTyped(cls))) return list.code;
      const to = cls && isTyped(cls) ? { av: objOf(cls), rep: 'ref', code: this.typedArray(cls, []) } : { av: OBJECT, rep: 'box', code: this.boxArray([]) }, k = 'x' + this.temps++;
      this.line(`for (u32 ${k} = ${from}; ${k} < (u32)PORF_ARR_LEN((u32)${list.code}); ${k}++) {`);
      this.append(to, { av: ANY, rep: 'box', code: `arr_bits((u32)${list.code}, ${k})` });
      this.line('}');
      return to.code;
    }
    if (list.av.f === ARGS) {
      const all = this.c.args.slice(from, this.c.argc).map(s => this.param('arg', s)), typed = cls && isTyped(cls);
      if (typed) {
        const to = this.temp('u32', this.typedArray(cls, all));
        if (this.c.argcs) this.line(`LEN(${to}) = targc > ${from} ? targc - ${from} : 0;`);
        return to;
      }
      const to = this.temp('u64', this.boxArray(all));
      if (this.c.argcs) this.line(`*(i32*)(MEM + (u32)${to}) = targc > ${from} ? targc - ${from} : 0;`);
      return to;
    }
    const c = this.arrays(list.av), a = this.em.conv(list, 'ref'), g = this.layout.group(c[0].elem), rep = this.layout.repOf(g), k = 'x' + this.temps++;
    const to = cls && isTyped(cls) ? { av: objOf(cls), rep: 'ref', code: this.typedArray(cls, []) } : { av: OBJECT, rep: 'box', code: this.boxArray([]) };
    const e = c.reduce((r, x) => join(r, x.elem.av), c[0].elem.av);
    this.line(`for (u32 ${k} = ${from}; ${k} < LEN(${a}); ${k}++) {`);
    if (!isBot(e)) this.append(to, { av: e, rep, code: `M(G${g.id}, ELS(${a}), 8 + ${k} * ${SIZE[rep]})` });
    this.line('}');
    return to.code;
  };
  B.boxArray = function (args) { return this.gen({ type: 'ArrayExpression', elements: this.operands(args) }).code; };
  B.restArray = function (cls, args) { return cls && isTyped(cls) ? this.typedArray(cls, args) : this.boxArray(args); };

  B.forInKeys = function (i) {
    const v = this.val(i.a[0]), cls = this.av(i).o[0], { em } = this;
    // 0 when keys have to be looked for
    let shape = null;
    if (v.av.f & O || v.av.o.some(x => !isTyped(x))) (this.moreVars ??= new Map()).set(shape = `fs${i.id}`, 'u32').set(`fi${i.id}`, 'u32');
    const ownKeys = c => ({ text: String(c.id), v: this.a.keysOf(c, [], i.x._own) });
    // no array has a layout then
    if (!isTyped(cls)) return this.split(v, o => this.dispatch(o.av.o, o.code, ownKeys, keys => this.give(i, { type: 'ArrayExpression', elements: keys.map(literal) })),
      v => this.keysMemo(v, shape, l => this.assign(i, { av: OBJECT, rep: 'box', code: `(${ARRAY_B} | (u64)${l})` }), v => { const l = this.keysOf(v, shape); this.assign(i, l); return `(u32)${l.code}`; }));
    const rep = em.rep(cls.elem), set = code => this.set(i, code);
    const list = keys => {
      const e = em.image.elements(keys, rep), p = em.image.alloc(cls.size);
      em.image.set(p, cls.cid); em.image.set(p + 4, keys.length); em.image.set(p + 8, keys.length);
      em.image.relocs.push([ p + 12, 0, em.image.seg, false, e ]);
      return `(IMG + ${p})`;
    };
    const copy = v => {
      const from = this.temp('u32', `(u32)${this.keysOf(v, shape).code}`), n = this.temp('u32', `*(u32*)(MEM + ${from})`), k = 'x' + this.temps++;
      set(`arr_new(${cls.cid}, ${cls.size}, ${KIND[rep]}, ${n}, ${n} + 2)`);
      this.line(`for (u32 ${k} = 0; ${k} < ${n}; ${k}++) M(${em.struct(cls.elem)}, ELS(v${i.id}), 8 + ${k} * 8) = arr_bits(${from}, ${k});`);
      return `v${i.id}`;
    };
    if (isBot(cls.elem.av)) return set(list([]));
    this.split(v, o => this.dispatch(o.av.o, o.code, c => c.kind === 'array' ? { text: 'a', v: null } : ownKeys(c), keys => {
      if (keys) return set(list(keys));
      const n = this.temp('u32', `LEN(${o.code})`), k = 'x' + this.temps++;
      set(`arr_new(${cls.cid}, ${cls.size}, ${KIND[rep]}, ${n}, ${n} + 2)`);
      this.line(`for (u32 ${k} = 0; ${k} < ${n}; ${k}++) M(${em.struct(cls.elem)}, ELS(v${i.id}), 8 + ${k} * 8) = num_str(${k});`);
    }), v => {
      if (!(v.av.f & (S | O)) && !v.av.o.length) return set(list([]));
      this.keysMemo(v, shape, set, copy);
    });
  };
  // the same each time for a shape, until the next collection
  B.keysMemo = function (v, shape, found, make) {
    const { em } = this, site = shape && (this.link.keySites = (this.link.keySites ?? 0) + 1); // the library's loops use the same memo
    if (!site || site > 0xffff) return make(v);
    const o = { ...v, rep: 'box', code: this.temp('u64', em.conv(v, 'box')) }, m = 'x' + this.temps++;
    const plain = `(${o.code} >> 43) == (NULL_B >> 43) && (u32)${o.code} && *(u16*)(MEM + (u32)${o.code} + 6)`;
    this.line(`u64 ${m} = 0;`);
    this.line(`if (${plain}) {`);
    this.line(`if (!(u32)${em.conv(this.builtin('__Porffor_object_hasInheritedEnumerable', [ { ...o, av: ANY } ]), 'f64')}) ${m} = ${em.keyMemo()}(${o.code}, ${site}u, 0, 0);`);
    this.line('}');
    this.line(`if (${m}) {`);
    this.line(`${shape} = (u32)(${m} >> 32);`);
    found(`(u32)${m}`);
    this.line('} else {');
    const list = make(o);
    this.line(`if (${shape}) (void)${em.keyMemo()}(${o.code}, ${site}u, ${shape}, ${list});`);
    this.line('}');
  };
  E.keyMemo = function () {
    const u32 = name => ({ name, type: C.i32 });
    return this.helper('#key_memo', [ { name: '#o', type: C.u64 }, u32('#site'), u32('#shape'), u32('#list') ], C.u64, b => {
      b.line('static struct { u32 key, count, shape, list; } memo[512];');
      b.line('const u32 shape = *(u16*)(MEM + (u32)to + 6), key = shape | (u32)tsite << 16, at = (shape * 37u ^ (u32)tsite * 101u) & 511u;');
      b.line('if (tlist) { memo[at].key = key; memo[at].count = porf_gc_count; memo[at].shape = (u32)tshape; memo[at].list = (u32)tlist; return 0; }');
      b.line('return memo[at].key == key && memo[at].count == porf_gc_count ? (u64)memo[at].shape << 32 | memo[at].list : 0;');
    });
  };
  // o[k] with k from for in over o: the property is where the key is
  B.loopKey = function (o, k) {
    const through = x => { while (x.op === 'refine' || x.op === 'tdz') x = x.a[0]; return x; };
    k = through(k);
    if (k.op !== 'getelem' || k.a[0].op !== 'forinkeys' || through(k.a[0].a[0]) !== through(o)) return null;
    const shape = `fs${k.a[0].id}`, at = `fi${k.a[0].id}`;
    if (!this.moreVars?.has(at)) return null;
    const p = `(u32)${this.em.conv(this.val(o), 'box')}`;
    return { test: `${shape} > 0xffffu && *(u16*)(MEM + ${p} + 6) == (u16)${shape}`, get: () => {
      const v = this.temp('u32', `*(u32*)(MEM + ${p} + 12)`), n = `(${at} >> 3)`;
      return { av: ANY, rep: 'box', code: `porf_pack(porf_box(*(f64*)(MEM + ${v} + 8 + ${at} * 8ull + ${n} * 8ull), MEM[${v} + ${at} + ${n} * 64ull]))` };
    } };
  };
  B.keysOf = function (v, shape = null) {
    const code = `${this.em.forInList()}(${this.em.conv(v, 'box')}, ${shape ? `(u64)(uintptr_t)&${shape}` : '0'})`;
    return { av: OBJECT, rep: 'box', code: this.temp('u64', code) };
  };
  E.forInList = function () {
    return this.helper('#forin_list', [ { name: '#o', type: C.u64 }, { name: '#shape', type: C.u64 } ], C.u64, b => {
      const o = { av: ANY, rep: 'box', code: 'to' }, i32 = code => ({ av: NUMBER, rep: 'i32', code });
      const call = (name, args) => { const t = b.builtin(name, args); return `(u32)${b.em.conv(t, 'f64')}`; };
      b.line(`if ((to >> 43) == (NULL_B >> 43) && (u32)to) {`);
      b.line('const u32 shape = *(u16*)(MEM + (u32)to + 6);');
      b.line('if (shape) {');
      b.line(`if (!${call('__Porffor_object_hasInheritedEnumerable', [ o ])}) {`);
      b.line(`if ((${call('__Porffor_object_shapeKind', [ i32('(int)shape') ])} & 1u) == 0) {`);
      b.line('const u32 n = *(u16*)(MEM + (u32)to);');
      b.line(`const u32 d = ${call('__Porffor_object_shapeDescriptors', [ i32('(int)shape') ])} + 8;`);
      b.line('const u32 r = porf_arr_new(0, n);');
      b.line('u32 m = 0;');
      b.line(`for (u32 k = 0; k < n; k++) if (MEM[d + k * 12 + 8] & 4 && MEM[d + k * 12 + 9] != ${TYPES.symbol}) ((u64*)(MEM + PORF_ARR_ENT(r)))[m++] = porf_pack(porf_box((f64)*(u32*)(MEM + d + k * 12 + 4), MEM[d + k * 12 + 9]));`);
      b.line('PORF_ARR_LEN(r) = (i32)m;');
      // more than the shape when each key is where its property is
      b.line(`if (tshape) { u32 all = m == n; for (u32 k = 0; k < n && all; k++) all = (MEM[d + k * 12 + 8] & 1) == 0; *(u32*)(uintptr_t)tshape = shape | all << 16; }`);
      b.line(`return porf_pack(porf_box((f64)r, ${TYPES.array}));`);
      b.line('} } } }');
      b.line('if (tshape) *(u32*)(uintptr_t)tshape = 0;');
      b.line(`return ${b.gen({ type: 'CallExpression', optional: false, callee: ident('__Porffor_object_forInKeys'), arguments: [ b.operand(o) ] }).code};`);
    });
  };
  B.forInHas = function (i) {
    const v = this.val(i.a[0]), k = this.val(i.a[1]), t = 'x' + this.temps++;
    this.line(`int ${t} = 1;`);
    // proxies were asked when the keys were listed
    this.split(v, () => {}, v => {
      if (!(v.av.f & O) && !v.av.o.length) return;
      const b = this.em.conv(v, 'box'), shape = `fs${i.list.id}`, plain = this.moreVars?.has(shape);
      this.line(`if (${plain ? `!((${b} >> 43) == (NULL_B >> 43) && ${shape} && *(u16*)(MEM + (u32)${b} + 6) == (u16)${shape}) && ` : ''}ISOBJECT(${b}) && (${b} >> 43) != (PROXY_B >> 43)) {`);
      const r = this.gen({ type: 'BinaryExpression', operator: 'in', left: this.operand(k), right: this.operand({ ...v, av: withFlags(v.av, O) }) }, BOOLEAN);
      this.line(`${t} = ${this.em.conv(r, 'b')};`);
      this.line('}');
    });
    return { av: BOOLEAN, rep: 'b', code: t };
  };

  B.copied = function (v) {
    if (!v.av.o.some(isTyped)) return v;
    return { av: ANY, rep: 'box', code: `${this.em.copier()}(${this.em.conv(v, 'box')})`, effect: true };
  };

  E.helper = function (name, params, ret, write) {
    let f = this.helpers.get(name);
    if (f) return `\x01F${f.index}\x01`;
    f = this.link.newFunc({ name, params, retType: ret });
    this.helpers.set(name, f);
    const b = this.scratch(f);
    write.call(this, b);
    b.end('');
    return `\x01F${f.index}\x01`;
  };
  E.scratch = function (f) {
    const b = new Body(this, { ssa: { instrs: [], blocks: [], ops: new Set() }, mem: new Map(), sig: { params: [] }, nodes: [], fn: null }, { vals: [], reach: [], checks: null }, null);
    b.views = new Map();
    b.tries = 0;
    b.begin(f);
    return b;
  };
  const box2 = [ { name: '#o', type: C.u64 }, { name: '#k', type: C.u64 } ];
  const key = b => {
    b.line('if (UNLIKELY(JMAYOBJECT(porf_unpack(tk)))) {');
    b.line(`tk = ${b.em.conv(b.builtin('__ecma262_ToPrimitive_String', [ { av: ANY, rep: 'box', code: 'tk' } ]), 'box')};`);
    b.line('}');
  };
  E.typedHas = function () {
    return this.helper('#typed_has', box2, C.i32, b => {
      const { layout } = this;
      const sets = new Map();
      for (const c of layout.types) if (c.kind === 'array' || c.kind === 'object') {
        const names = c.kind === 'array' ? [ 'length' ] : [ ...c.fields.values() ].filter(f => f.exists && !isPrivate(f.name) && !isSymbolName(f.name) && !f.absent).map(f => f.name);
        const more = c.more ? layout.group(c.more).off : 0;
        if (!names.length && !more) continue;
        const key = `${c.kind === 'array'} ${more} ${JSON.stringify(names)}`, e = sets.get(key);
        if (e) e.classes.push(c.cid); else sets.set(key, { classes: [ c.cid ], names, more, array: c.kind === 'array' });
      }
      b.line('const u32 o = (u32)to; const u64* names = 0; u32 count = 0, more = 0; int array = 0;');
      b.line('switch (CID(o)) {');
      for (const { classes, names, more, array } of sets.values()) {
        const list = names.length ? `static const u64 list[] = { ${names.map(x => this.str(x)).join(', ')} }; names = list; count = ${names.length};` : '';
        b.line(`${classes.map(x => `case ${x}:`).join(' ')} { ${list}${more ? ` more = ${more};` : ''}${array ? ' array = 1;' : ''} break; }`);
      }
      b.line('default: return 0; }');
      b.line('for (u32 i = 0; i < count; i++) if (str_eq(tk, names[i])) return 1;');
      if (sets.size && [ ...sets.values() ].some(x => x.array)) b.line(`if (array) { const i64 at = d2idx(key_num(tk)); if (at >= 0 && at < LEN(o) && str_eq(num_str((double)at), tk)) return !(ELKIND(ELS(o)) & GAPS) || ${this.typedGet()}(to, tk) != JV_UNDEFINED_BITS; }`);
      if ([ ...sets.values() ].some(x => x.more)) {
        b.line('if (more) {');
        b.line('const u64 m = M(Raw8, o, more);');
        b.line('if (m != JV_UNDEFINED_BITS) {');
        b.line(`return ${this.conv(b.gen(callOf(ident('__Object_hasOwn'), [ b.operand({ av: OBJECT, rep: 'box', code: 'm' }), b.operand({ av: STRING, rep: 'box', code: 'tk' }) ]), BOOLEAN), 'b')};`);
        b.line('}');
        b.line('}');
      }
      b.line('return 0;');
    });
  };
  // which of these a name is
  E.nameLookup = function (f, ids) {
    const b = this.scratch(f), starts = new Map();
    for (const [ name, id ] of ids) {
      if (isSymbolName(name)) { b.line(`if (ts == ${this.str(name)}) return ${id};`); continue; }
      const at = name.length << 8 | name.charCodeAt(0) & 0xff, l = starts.get(at);
      if (l) l.push(name); else starts.set(at, [ name ]);
    }
    const look = (on, sets) => {
      b.line(`if ((ts >> 43 & 0xFF) != ${TYPES.symbol}) switch (${on}) {`);
      for (const [ at, names ] of sets) b.line(`case ${at}: ${names.map(x => `if (str_eq_slow(ts, ${this.str(x)})) return ${ids.get(x)};`).join(' ')} break;`);
      b.line('}');
    };
    if (ids.size > 32) {
      let size = 64;
      while (size < ids.size) size *= 2;
      const buckets = new Map();
      for (const [ at, names ] of [ ...starts ]) {
        const left = names.filter(x => {
          const h = hashOf(x);
          if (h === null) return true;
          const l = buckets.get(h & size - 1);
          if (l) l.push(x); else buckets.set(h & size - 1, [ x ]);
          return false;
        });
        if (left.length) starts.set(at, left); else starts.delete(at);
      }
      look(`(u32)${this.link.call('__Porffor_object_hash', [ piece(C.jsval, 'up_obj(ts)') ]).text} & ${size - 1}u`, buckets);
    }
    if (starts.size) look('SLEN(ts) ? SLEN(ts) << 8 | *SCHARS(ts) : 0', starts);
    b.line('return 0;');
    b.end('');
  };
  E.typedGet = function () {
    return this.helper('#typed_get', box2, C.u64, b => {
      const { a, layout } = this, ids = new Map(), lookup = this.link.newFunc({ name: '#typed_name', params: [ { name: '#s', type: C.u64 } ], retType: C.u32 });
      const named = list => {
        if (!list.length) return [];
        const cases = list.map(([ name, code ]) => { if (!ids.has(name)) ids.set(name, ids.size + 1); return `case ${ids.get(name)}: return ${code};`; });
        const numbers = list.filter(([ name ]) => isNumberName(name)), whole = numbers.filter(([ name ]) => /^\d{1,9}$/.test(name));
        const byText = [ `if (!known) { known = 1; name = \x01F${lookup.index}\x01(s); }`, `switch (name) { ${cases.join('\n')} }` ];
        if (numbers.length > whole.length) return [ text, ...byText ];
        return [ ...whole.length ? [ `if (ISNUM(tk)) switch (d2idx(UD(tk))) { ${whole.map(([ name, code ]) => `case ${name}: return ${code};`).join('\n')} }`, 'else {' ] : [ 'if (!ISNUM(tk)) {' ], ...byText, '}' ];
      };
      key(b);
      b.line(`u32 o = (u32)to, name = 0, known = 0; u64 s = (tk >> 43 & 0xFF) == ${TYPES.symbol} ? tk : ISNUM(tk) ? 0 : box_str(tk);`);
      const text = 'if (s == 0) s = box_str(tk);';
      b.line('for (;;) switch (CID(o)) {');
      // classes that are read alike share a case
      const shared = new Map(), protos = new Map();
      const any = text => text.replace(/\bM\(G(\d+), /g, (_, n) => `M(Any_${CTYPE[layout.repOf(layout.groups[+n])]}, `);
      const add = (c, lines) => { const k = any(lines.join('\n')), l = shared.get(k); if (l) l.push(c.cid); else shared.set(k, [ c.cid ]); };
      const field = (c, f) => b.source(c, f.name, 'o').v;
      const up = c => {
        const p = c.proto;
        if (!p || isTyped(p) && !p.single && !c.up) return 'return JV_UNDEFINED_BITS;';
        if (isTyped(p)) return `o = ${b.above(c, p, 'o')}; continue;`;
        if (!protos.has(p.single)) protos.set(p.single, protos.size);
        return `goto P${protos.get(p.single)};`;
      };
      for (const c of layout.types) if (c.whole || c.more || c.kind === 'array') {
        const lines = [], list = [], line = s => { if (c.more) b.line(s); else lines.push(s); };
        if (c.more) b.line(`case ${c.cid}: {`);
        if (c.kind === 'array') {
          const g = layout.group(c.elem), rep = layout.repOf(g);
          line(`const i64 at = d2idx(ISNUM(tk) ? UD(tk) : key_num(tk));`);
          line(`if (at >= 0 && (ISNUM(tk) || str_eq(num_str((double)at), s))) return at < LEN(o) ? ${isBot(c.elem.av) ? 'JV_UNDEFINED_BITS' : this.conv({ av: c.elem.av, rep, code: `M(G${g.id}, ELS(o), 8 + at * ${SIZE[rep]})` }, 'box')} : JV_UNDEFINED_BITS;`);
          list.push([ 'length', 'BD((double)LEN(o))' ]);
        } else for (const f of c.fields.values()) if (f.exists && !f.accessor) {
          const v = field(c, f);
          if (!v.effect) list.push([ f.name, this.conv(v, 'box') ]);
        }
        if (c.kind === 'func') for (const [ name, code ] of [ [ 'name', this.str(c.fn.jsName) ], [ 'length', this.literal(constAV(c.fn.length ?? 0), 'box') ] ]) if (!list.some(x => x[0] === name)) list.push([ name, code ]);
        named(list).forEach(line);
        if (c.more) {
          const g = layout.group(c.more);
          b.line(`const u64 m = M(G${g.id}, o, ${g.off});`);
          b.line('if (m != JV_UNDEFINED_BITS) {');
          b.line(text);
          const m = { av: OBJECT, rep: 'box', code: 'm' }, k = { av: new AV(S | SYM), rep: 'box', code: 's' };
          const has = b.gen(callOf(ident('__Object_hasOwn'), [ b.operand(m), b.operand(k) ]), BOOLEAN);
          b.line(`if (${this.conv(has, 'b')}) return ${this.conv(b.gen(memberAt(b.operand(m), b.operand(k))), 'box')};`);
          b.line('}');
          b.line(up(c));
          b.line('}');
        } else add(c, [ ...lines, up(c) ]);
      }
      const above = new Set(layout.types.map(c => c.proto));
      for (const c of layout.types) if (!(c.whole || c.more || c.kind === 'array') && c.kind === 'object' && (c.single || above.has(c))) {
        const list = [];
        for (const f of c.fields.values()) if (f.exists && !f.accessor && (f.stored || layout.isConst(a.lookup(c, f.name)))) list.push([ f.name, this.conv(field(c, f), 'box') ]);
        add(c, [ ...named(list), up(c) ]);
      }
      for (const [ text, cids ] of shared) { b.line(cids.map(x => `case ${x}:`).join(' ') + ' {'); b.line(text); b.line('}'); }
      b.line('default: return JV_UNDEFINED_BITS; }');
      b.line('return JV_UNDEFINED_BITS;');
      for (const [ o, n ] of protos) {
        b.line(`P${n}: {`);
        b.line(text);
        const k = { av: new AV(S | SYM), rep: 'box', code: 's' };
        if (o.native === 'RegExp') this.link.wantAll('RegExp');
        if (o.native === 'RegExp') b.line(`return ${this.conv(b.builtin('__Porffor_object_getWithReceiver', [ b.gen(this.realmNode(o)), k, { av: OBJECT, rep: 'box', code: 'to' } ]), 'box')};`);
          else b.line(`return ${this.conv(b.gen(memberAt(a.clsOf(o).realm ? this.realmNode(o) : b.operand(b.staticV(o)), b.operand(k))), 'box')};`);
        b.line('}');
      }
      this.nameLookup(lookup, ids);
    });
  };
  E.typedSet = function () {
    return this.helper('#typed_set', [ ...box2, { name: '#v', type: C.u64 } ], C.none, b => {
      const { layout } = this;
      key(b);
      b.line(`const u32 o = (u32)to; const u64 s = (tk >> 43 & 0xFF) == ${TYPES.symbol} ? tk : box_str(tk);`);
      b.line('switch (CID(o)) {');
      for (const c of layout.types) if (c.more || c.filled) {
        b.line(`case ${c.cid}: {`);
        const v = av => ({ av, rep: 'box', code: 'tv' });
        if (c.kind === 'array') {
          b.line('const i64 at = d2idx(ISNUM(tk) ? UD(tk) : key_num(tk));');
          b.line(`if (at >= 0 && (ISNUM(tk) || str_eq(num_str((double)at), s))) {`);
          if (!isBot(c.elem.av)) b.putelem('o', [ c ], 'at', v(c.elem.av));
          b.line('return; }');
          b.line(`if (str_eq(s, ${this.str('length')})) { arr_setlen(o, ${KIND[layout.repOf(layout.group(c.elem))]}, box_num(tv)); return; }`);
        } else for (const f of c.fields.values()) if (f.exists && f.stored) {
          if (c.kind === 'func' && f.name === 'prototype') continue;
          b.line(`if (str_eq(s, ${this.str(f.name)})) {`);
          b.store(f, 'o', layout.group(f).off, v(f.av));
          b.line('return; }');
        }
        if (c.kind === 'func') b.line(`if (str_eq(s, ${this.str('prototype')})) ${b.throwText('TypeError', "Cannot assign to read only property 'prototype' of a function")}`);
        if (!c.more) { b.line('return; }'); continue; }
        const g = layout.group(c.more);
        b.line(`if (M(G${g.id}, o, ${g.off}) == JV_UNDEFINED_BITS) {`);
        const made = b.gen({ type: 'ObjectExpression', properties: [] });
        b.line(`M(G${g.id}, o, ${g.off}) = ${made.code}; WB(o, ${g.off}, 0);`);
        b.line('}');
        b.line(`{ const u64 m = M(G${g.id}, o, ${g.off});`);
        b.genVoid({ type: 'AssignmentExpression', operator: '=', left: memberAt(b.operand({ av: OBJECT, rep: 'box', code: 'm' }), b.operand({ av: new AV(S | SYM), rep: 'box', code: 's' })), right: b.operand({ av: ANY, rep: 'box', code: 'tv' }) });
        b.line('} return; }');
      }
      b.line('}');
    });
  };
  E.typedStr = function () {
    return this.helper('#typed_str', [ { name: '#o', type: C.u64 } ], C.u64, b => {
      const { layout } = this;
      b.line('if (!ISTYPED(to)) {');
      b.line('if (!ISOBJECT(to)) return box_str(to);');
      b.line(`return ${this.conv(b.builtin('__ecma262_ToString', [ { av: OBJECT, rep: 'box', code: 'to' } ], STRING), 'box')};`);
      b.line('}');
      b.line('const u32 o = (u32)to; u64 r = EMPTY_B;');
      b.line('switch (CID(o)) {');
      for (const c of layout.types) {
        if (!c.strung) continue;
        b.line(`case ${c.cid}: {`);
        b.toPrimitive(null, { av: objOf(c, c.single), rep: 'ref', code: 'o' }, 'string', v => b.line(`r = ${b.str(v)};`));
        b.line('break; }');
      }
      b.line('}');
      b.line('return r;');
    });
  };
  const CTOR = 'The constructor of an object was asked for by a name made at runtime, build with --no-names';
  // puts the refused function in place of a constructor this read passes over, see passedOver
  B.over = function (i) {
    const v = this.slow ?? this, of = v.av(i.a[0]) instanceof AV && v.av(i) instanceof AV ? this.a.overs(v.av(i.a[0]), v.av(i.a[1])).filter(x => !v.av(i).o.includes(x)) : [];
    const f = of.length ? this.em.overFor(of) : null, r = code => f ? `${f}(${code})` : code;
    r.of = f;
    return r;
  };
  // what is used here when it can be a refused one. all: also where nothing says so
  B.willing = function (v, all = false) {
    if (!(v.av instanceof AV) || !v.av.o.some(x => x.refused) && !(all && v.av.f & O)) return v;
    const av = withFlags(v.av, -1, v.av.o.filter(x => !x.refused)), b = this.temp('u64', this.em.conv(v, 'box'));
    this.line(`if (UNLIKELY(REFUSED(${b}))) ${this.refusal(CTOR)}`);
    return !av.f && av.o.length > 0 && av.o.every(isTyped) ? { av, rep: 'ref', code: this.em.conv({ av, rep: 'box', code: b }, 'ref') } : { av, rep: 'box', code: b };
  };
  E.overFor = function (list) {
    list = [ ...new Set(list) ].sort((x, y) => x.id - y.id);
    const names = this.overNames ??= new Map(), key = list.map(x => x.id).join();
    if (!names.has(key)) names.set(key, `#over${names.size}`);
    return this.helper(names.get(key), [ { name: '#v', type: C.u64 } ], C.u64, b => {
      const to = c => `return ${FUNC_B} | \x01R${this.refusing(c.fn).index}\x01;`, typed = list.filter(isTyped);
      if (typed.length) {
        b.line('if (ISTYPED(tv)) switch (CID((u32)tv)) {');
        for (const c of typed) b.line(`case ${c.cid}: ${to(c)}`);
        b.line('}');
      }
      for (const c of list) if (!isTyped(c)) b.line(`if (tv == ${this.conv(b.constSource(objOf(c, c.single)).v, 'box')}) ${to(c)}`);
      b.line('return tv;');
    });
  };
  E.refusing = function (fn) {
    let f = (this.refusals ??= new Map()).get(fn);
    if (f) return f;
    this.refusals.set(fn, f = this.link.newFunc({ name: `${fn.name || 'anonymous'}_refused`, jsName: fn.jsName, jsLength: fn.length ?? 0, params: [ { name: '#newtarget', type: C.jsval }, { name: '#this', type: C.jsval } ], retType: C.jsval, constr: true, strict: true, onlyConstr: true, internal: true }));
    this.link.useFunction(f);
    const b = this.scratch(f);
    b.line(b.refusal(CTOR));
    b.line('return JV_UNDEFINED;');
    b.end('');
    return f;
  };
  E.unlisted = function (text) {
    if (this.unlistedFunc) return this.unlistedFunc;
    const f = this.unlistedFunc = this.link.newFunc({ name: '#unlisted', jsName: '', jsLength: 0, params: [ { name: '#newtarget', type: C.jsval }, { name: '#this', type: C.jsval } ], retType: C.jsval, constr: true, strict: true });
    this.link.useFunction(f);
    const b = this.scratch(f);
    b.line(b.throwText('TypeError', text));
    b.line('return JV_UNDEFINED;');
    b.end('');
    return f;
  };
  E.stand = function (fn) {
    let f = (this.stands ??= new Map()).get(fn);
    if (f) return f;
    this.stands.set(fn, f = this.link.newFunc({ name: `${fn.name || 'anonymous'}_stand`, jsName: fn.jsName, jsLength: 0, params: [ { name: '#newtarget', type: C.jsval }, { name: '#this', type: C.jsval } ], retType: C.jsval, constr: true, strict: true, onlyConstr: !!fn.cls }));
    this.link.useFunction(f);
    const b = this.scratch(f);
    b.line('return JV_UNDEFINED;');
    b.end('');
    return f;
  };
  // for printing
  E.copier = function () {
    return this.helper('#typed_copy', [ { name: '#o', type: C.u64 } ], C.u64, b => {
      const { layout } = this;
      const self = `\x01F${this.helpers.get('#typed_copy').index}\x01`;
      this.extra.push({ text: 'static u64 copy_from[64], copy_to[64]; static u32 copy_depth;' });
      b.line('if (!ISTYPED(to)) return to;');
      b.line('for (u32 i = 0; i < copy_depth; i++) if (copy_from[i] == to) return copy_to[i];');
      b.line('if (copy_depth == 64) return JV_UNDEFINED_BITS;');
      b.line('const u32 o = (u32)to; u64 r = JV_UNDEFINED_BITS; copy_from[copy_depth] = to;');
      b.line('switch (CID(o)) {');
      const r = { av: OBJECT, rep: 'box', code: 'r' };
      for (const c of layout.types) if (c.printed) {
        b.line(`case ${c.cid}: {`);
        if (c.kind === 'func') { b.line(`return ${FUNC_B} | \x01R${this.stand(c.fn).index}\x01; }`); continue; }
        const made = b.gen(c.kind === 'array' ? { type: 'ArrayExpression', elements: [] } : c.kind === 'regexp' ? { type: 'NewExpression', callee: ident('RegExp'), arguments: [ literal(regexOf(c).source), literal(regexOf(c).flags) ] } : { type: 'ObjectExpression', properties: [] });
        if (c.kind === 'regexp') { b.line(`return ${made.code}; }`); continue; }
        b.line(`r = copy_to[copy_depth++] = ${made.code};`);
        const maker = c.kind === 'object' && c.ctor ? layout.a.byProto?.get(c.proto) ?? c.proto?.fields.get('constructor')?.av.o[0] : null;
        if (maker?.fn?.name) {
          const f = { av: ANY, rep: 'box', code: `(${FUNC_B} | \x01R${this.stand(maker.fn).index}\x01)` };
          b.builtinVoid('__Porffor_object_setPrototype', [ r, b.gen(member(b.operand(f), 'prototype')) ]);
        }
        if (c.kind === 'array') {
          const g = layout.group(c.elem), rep = layout.repOf(g);
          b.line('for (u32 i = 0; i < LEN(o); i++) {');
          b.line(`const u64 x = ${isBot(c.elem.av) ? 'JV_UNDEFINED_BITS' : `${self}(${this.conv({ av: c.elem.av, rep, code: `M(G${g.id}, ELS(o), 8 + i * ${SIZE[rep]})` }, 'box')})`};`);
          b.genVoid(callOf(member(b.operand({ av: OBJECT, rep: 'box', code: 'r' }), 'push'), [ b.operand({ av: ANY, rep: 'box', code: 'x' }) ]));
          b.line('}');
          if (c.match) for (const [ key, v ] of [ [ 'index', b.source(c, 'index', 'o').v ], [ 'input', b.source(c, 'input', 'o').v ], [ 'groups', this.constV(undefined) ] ])
            b.genVoid({ type: 'AssignmentExpression', operator: '=', left: member(b.operand(r), key), right: b.operand(v) });
        } else for (const f of new Set([ ...[ ...c.insts ].sort((x, y) => y.props.size - x.props.size).flatMap(x => [ ...x.props.keys() ].map(k => c.fields.get(k)).filter(Boolean)), ...c.fields.values() ])) if (f.exists && f.e && f.stored && !isPrivate(f.name)) {
          b.line('{');
          b.line(`const u64 x = ${self}(${this.conv(b.source(c, f.name, 'o').v, 'box')});`);
          if (f.absent) b.line('if (x != JV_UNDEFINED_BITS) {'); // may never have been set
          b.genVoid({ type: 'AssignmentExpression', operator: '=', left: member(b.operand(r), f.name), right: b.operand({ av: ANY, rep: 'box', code: 'x' }) });
          b.line(f.absent ? '} }' : '}');
        }
        b.line('copy_depth--; return r; }');
      }
      b.line('}');
      b.line('return JV_UNDEFINED_BITS;');
    });
  };

  // made first, then linked. true when there was something to do
  E.symbolNodes = function () {
    if (this.main) return;
    const own = new Map([ ...this.a.realm.globals.get('Symbol').props ].filter(x => typeof x[1].v === 'symbol').map(([ k, p ]) => [ p.v, k ]));
    symbolNode = s => own.has(s) ? { type: 'MemberExpression', object: ident('Symbol'), property: ident(own.get(s)), computed: false, optional: false } : ({ type: 'Value', v: { av: SYMBOL, rep: 'box', code: this.static(s) } });
  };
  E.startup = function () {
    if (this.main && !this.start && !this.statics.size && !this.lateWides.length && !this.a.it.touched.size) return false;
    const st = this.start ??= { make: null, protos: null, plans: null, fill: null, done: new Map(), touched: false };
    const open = name => {
      const f = this.link.newFunc({ name, params: [], retType: C.none, internal: !!this.main, once: true });
      this.link.useFunction(f, false);
      return this.scratch(f);
    };
    let any = false;
    if (!st.touched) {
      st.touched = true;
      if (!this.main) this.guardNatives(() => st.guard ??= open('#statics_guard'));
      for (const [ o, keys ] of this.a.it.touched) for (const k of keys) {
        const p = o.props.get(k);
        if (!p || p.at || typeof k !== 'string') continue;
        any = true;
        (st.fill ??= open('#statics_fill')).given(o, k);
      }
    }
    const wides = this.lateWides;
    this.lateWides = [];
    for (const [ at, v ] of wides) {
      any = true;
      st.link ??= open('#statics_link');
      const x = st.link.staticV(v);
      (st.wides ??= []).push([ at, x ]);
    }
    const alike = new Map(); // plain objects by their keys
    for (const [ o, slots ] of this.statics) {
      const n = st.done.get(o) ?? 0;
      if (n === slots.length) continue;
      any = true;
      st.make ??= open('#statics_make');
      st.fill ??= open('#statics_fill');
      st.link ??= open('#statics_link');
      const first = slots[0];
      if (typeof o === 'symbol') {
        const { realm } = this.a, own = realm.globals.get('Symbol').props, name = [ ...own.keys() ].find(k => own.get(k).v === o), shared = [ ...this.a.it.symbols ].find(x => x[1] === o);
        if (n === 0) st.make.line(`${first} = ${st.make.gen(name ? member(ident('Symbol'), name) : shared ? callOf(member(ident('Symbol'), 'for'), [ literal(shared[0]) ]) : callOf(ident('Symbol'), o.description === undefined ? [] : [ literal(o.description) ])).code};`);
        for (const s of slots.slice(Math.max(n, 1))) st.link.line(`${s} = ${first};`);
        st.done.set(o, slots.length);
        continue;
      }
      if (this.a.clsOf(o).realm) { // the language's own
        for (const s of slots.slice(n)) st.link.line(`${s} = ${this.conv(st.link.staticV(o), 'box')};`);
        st.done.set(o, slots.length);
        continue;
      }
      if (n === 0) {
        const chained = this.chained?.has(o), keys = chained ? null : this.plainStatic(o);
        // what classes inherit from first: whether a name of an object hides one there is asked as it gets it
        if (keys === null) { this.makeStatic(o, first, st.make, chained ? st.protos ??= open('#statics_protos') : st.fill); this.guardStatic(o, first, () => st.guard ??= open('#statics_guard')); }
        else {
          const l = alike.get(keys);
          if (l) l.push([ o, first ]); else alike.set(keys, [ [ o, first ] ]);
        }
      }
      for (const s of slots.slice(Math.max(n, 1))) st.link.line(`${s} = ${first};`);
      st.done.set(o, slots.length);
    }
    for (const list of alike.values()) {
      if (list.length > 8) this[list[0][0].kind === 'array' ? 'makeStaticArrays' : 'makeStatics'](list, st.make, st.fill);
        else for (const [ o, at ] of list) this.makeStatic(o, at, st.make, st.fill);
    }
    if (this.registerPlans(() => st.plans ??= open('#statics_plans'))) any = true;
    return any;
  };
  B.given = function (o, k) {
    const p = o.props.get(k);
    // not followed, so it has no layout
    const unread = x => x instanceof HObj && isTyped(this.a.clsOf(x)) && this.a.clsOf(x).cid === undefined;
    this.line('{');
    this.define(this.em.realmNode(o), k, [ p.v, p.get, p.set ].some(unread) ? { ...p, v: undefined, get: null, set: null } : p, o);
    this.line('}');
  };
  B.define = function (obj, k, p, o) {
    const key = keyNode(k);
    if ((p.get || p.set) && p.fixed)
      return this.genVoid(callOf(ident('__Porffor_object_defineAccessor'), [ obj, key, this.operand(this.staticV(p.get)), this.operand(this.staticV(p.set)), { type: 'Literal', value: p.e ? 0b0101 : 0b0001 } ]));
    if (p.get || p.set) {
      for (const x of [ 'get', 'set' ]) if (p[x]) this.genVoid(callOf(ident(`__Porffor_object_${p.e ? 'expr' : 'class'}_${x}`), [ obj, key, this.operand(this.staticV(p[x])) ]));
      return;
    }
    if (p.ro || p.fixed || this.em.guarded(o, k) || o.kind === 'function' && (k === 'name' || k === 'length')) return this.genVoid(callOf(ident('__Porffor_object_define'), [ obj, key, this.operand(this.staticV(p.v)), { type: 'Literal', value: (p.ro ? 0 : 0b1000) | (p.e ? 0b0100 : 0) | (p.fixed ? 0 : 0b0010) } ]));
    if (p.e && k === '__proto__') return this.genVoid(callOf(ident('__Porffor_object_expr_init'), [ obj, key, this.operand(this.staticV(p.v)) ]));
    if (p.e) return this.genVoid({ type: 'AssignmentExpression', operator: '=', left: member(obj, k), right: this.operand(this.staticV(p.v)) });
    this.genVoid(callOf(ident('__Porffor_object_class_method'), [ obj, key, this.operand(this.staticV(p.v)) ]));
  };
  B.staticV = function (v) {
    if (Object.is(v, -0) || typeof v === 'number' && !Number.isFinite(v)) return { av: constAV(v), rep: 'f64', code: cnum(v) };
    const av = this.a.avOf(v === HOLE ? undefined : v), rep = valueRep(av);
    return { av, rep, code: this.em.literal(av, rep) };
  };
  // a setter or read-only property in what it inherits from
  E.guarded = function (o, k) {
    for (let q = o.proto; q; q = q.proto) { const p = q.props.get(k); if (p) return !!(p.get || p.set || p.ro); }
    return false;
  };
  E.plainStatic = function (o) {
    const { realm } = this.a;
    if (o.kind === 'array') return o.props.size || o.proto !== realm.ArrayPrototype || o.elems.includes(HOLE) ? null : 'array';
    if (o.kind !== 'object' || !o.props.size || o.props.size > 32) return null;
    for (const [ k, p ] of o.props) if (p.get || p.set || !p.e || p.ro || p.fixed || k === '__proto__' || this.guarded(o, k)) return null;
    return `${o.proto === realm.ObjectPrototype ? '' : o.proto?.id ?? null} ${JSON.stringify([ ...o.props.keys() ])}`;
  };
  E.makeStaticArrays = function (list, make, fill) {
    const { image } = this, table = image.alloc(list.length * 16);
    list.forEach(([ o, at ], n) => {
      const len = o.elems.length, e = image.alloc(len * 8), row = table + n * 16;
      image.set(row, slotOf(at)); image.set(row + 4, len); image.set(row + 8, e);
      o.elems.forEach((v, k) => image.put(e + k * 8, v, 'box'));
    });
    const loop = `for (u32 k = 0; k < ${list.length}; k++) {`, row = `IMG + ${table} + k * 16`, slot = `M(Raw8, IMG + M(Raw, ${row}, 0), 0)`;
    make.line(loop);
    make.line(`${slot} = ${make.gen({ type: 'ArrayExpression', elements: [] }).code};`);
    make.line('}');
    fill.line(`${loop} const u32 n = M(Raw, ${row}, 4), e = M(Raw, ${row}, 8);\nfor (u32 i = 0; i < n; i++) (void)porf_arr_push((u32)${slot}, porf_unpack(M(Raw8, IMG + e + i * 8, 0)));\n}`);
  };
  // made from a table: where each is kept, then its values
  E.makeStatics = function (list, make, fill) {
    const { image } = this, keys = [ ...list[0][0].props.keys() ], size = 8 + keys.length * 8, table = image.alloc(list.length * size);
    list.forEach(([ o, at ], n) => {
      image.set(table + n * size, slotOf(at));
      keys.forEach((k, j) => image.put(table + n * size + 8 + j * 8, o.props.get(k).v, 'box'));
    });
    const loop = `for (u32 k = 0; k < ${list.length}; k++) {`, row = `IMG + ${table} + k * ${size}`, slot = `M(Raw8, IMG + M(Raw, ${row}, 0), 0)`;
    make.line(loop);
    make.line(`${slot} = ${make.gen({ type: 'ObjectExpression', properties: [] }).code};`);
    make.line('}');
    fill.line(loop);
    const self = { av: objOf(this.a.clsOf(list[0][0]), null), rep: 'box', code: slot }, { proto } = list[0][0];
    if (proto !== this.a.realm.ObjectPrototype) fill.builtinVoid('__Porffor_object_setPrototype', [ self, proto ? fill.staticV(proto) : this.constV(null) ]);
    keys.forEach((k, j) => {
      fill.line('{');
      fill.genVoid({ type: 'AssignmentExpression', operator: '=', left: member(fill.operand(self), k), right: fill.operand({ av: ANY, rep: 'box', code: `M(Raw8, ${row}, ${8 + j * 8})` }) });
      fill.line('}');
    });
    fill.line('}');
  };
  E.makeStatic = function (o, at, make, fill) {
    const c = this.a.clsOf(o), self = { av: objOf(c, null), rep: 'box', code: at };
    make.line('{');
    fill.line('{');
    switch (o.kind) {
      case 'function': {
        const f = this.genericOf(c), e = c.env;
        if (!this.recorded(f, o)) {
          make.line(`${at} = ${FUNC_B} | porf_fn_new(\x01I${f.index}\x01, ${e && this.layout.dynamic(e) ? `IMG + ${this.image.env(e)}` : 0});`);
          break;
        }
        make.line(`${at} = ${FUNC_B} | \x01R${f.index}\x01;`);
        if (e && this.layout.dynamic(e)) make.line(`*(u32*)(MEM + \x01R${f.index}\x01 + 4) = IMG + ${this.image.env(e)};`);
        break;
      }
      case 'array': make.line(`${at} = ${make.gen({ type: 'ArrayExpression', elements: [] }).code};`); break;
      case 'regexp': make.line(`${at} = ${make.gen({ type: 'NewExpression', callee: ident('RegExp'), arguments: [ literal(o.source), literal(o.flags) ] }).code};`); break;
      case 'object': make.line(`${at} = ${make.gen({ type: 'ObjectExpression', properties: [] }).code};`); break;
      case 'host': make.line(`${at} = ${make.gen({ type: 'NewExpression', callee: ident(o.type), arguments: [] }).code};`); break;
      default: make.line(`${at} = ${make.gen({ type: 'NewExpression', callee: ident(o.errorName ?? 'Error'), arguments: [] }).code};`);
    }
    const proto = o.proto, usual = this.a.realm[{ function: 'Function', array: 'Array', regexp: 'RegExp' }[o.kind] ? { function: 'FunctionPrototype', array: 'ArrayPrototype', regexp: 'RegExpPrototype' }[o.kind] : 'ObjectPrototype'];
    if (proto !== (o.kind === 'host' ? this.a.realm[o.type + 'Prototype'] : usual)) fill.builtinVoid('__Porffor_object_setPrototype', [ self, proto ? fill.staticV(proto) : this.constV(null) ]);
    if (o.kind === 'host' && o.data.size) {
      const n = o.data.size, e = this.image.alloc(n * 16), item = k => fill.operand({ av: ANY, rep: 'box', code: `M(Raw8, IMG + ${e} + i * 16, ${k * 8})` });
      [ ...o.data ].forEach((x, i) => x.forEach((v, k) => this.image.put(e + i * 16 + k * 8, v, 'box')));
      fill.line(`for (u32 i = 0; i < ${n}; i++) {`);
      fill.genVoid(callOf(member(fill.operand(self), o.type.endsWith('Map') ? 'set' : 'add'), o.type.endsWith('Map') ? [ item(0), item(1) ] : [ item(0) ]));
      fill.line('}');
    }
    if (o.kind === 'array' && o.elems.length) {
      const n = o.elems.length, e = this.image.alloc(n * 8);
      o.elems.forEach((v, k) => this.image.put(e + k * 8, v, 'box'));
      fill.line(`for (u32 i = 0; i < ${n}; i++) (void)porf_arr_push((u32)${at}, porf_unpack(M(Raw8, IMG + ${e} + i * 8, 0)));`);
      for (let from = 0, to; from < n; from = to + 1) {
        to = from;
        while (o.elems[to] === HOLE) to++;
        if (to === from) continue;
        fill.line(`for (u32 i = ${from}; i < ${to}; i++) {`);
        fill.genVoid({ type: 'UnaryExpression', operator: 'delete', prefix: true, argument: memberAt(fill.operand(self), fill.operand({ av: LENGTH, rep: 'i32', code: 'i' })) });
        fill.line('}');
      }
    }
    for (const [ k, p ] of o.props) {
      if (o.kind === 'regexp' && k === 'lastIndex') {
        if (p.v) { fill.line('{'); fill.define(fill.operand(self), k, { ...p, e: true }, o); fill.line('}'); }
        continue;
      }
      fill.line('{');
      if (isPrivate(k)) {
        for (const x of [ 'get', 'set' ]) if (p[x]) fill.builtinVoid('__Porffor_private_accessor', [ self, this.constV(k), fill.staticV(p[x]), this.constV(x === 'set') ]);
        if (!p.get && !p.set) fill.builtinVoid('__Porffor_private_define', [ self, this.constV(k), fill.staticV(p.v) ]);
      } else if (o.fn?.constructs && k === 'prototype') fill.builtinVoid('__Porffor_object_givePrototype', [ self, fill.staticV(p.v), this.constV(!!p.ro) ]);
        else fill.define(fill.operand(self), k, p, o);
      fill.line('}');
    }
    make.line('}');
    fill.line('}');
  };
  // names one of the language's objects or a class's prototype isn't to be given, as __Porffor_object_guardNames takes them
  // watched: methods are called directly by names nothing refuses to change there
  E.guardList = function (all, chain = false, watched = false) {
    const { image } = this, symbols = all.filter(isSymbolName), names = all.filter(x => !isSymbolName(x)).map(hashOf), first = 24 + (names.length + 1 >> 1) * 8;
    if (names.includes(null)) throw new Error('a name without a hash');
    const list = image.alloc(first + symbols.length * 8);
    [ 0, 0, chain ? 1 : 0, names.length, symbols.length, watched ? 1 : 0, ...names ].forEach((x, k) => image.set(list + k * 4, x));
    symbols.forEach((x, k) => image.box(list + first + k * 8, symbolOf(x)));
    return { av: NUMBER, rep: 'i32', code: `(int)(IMG + ${list})` };
  };
  E.guardStatic = function (o, at, guard) {
    const taken = this.a.takenNames(this.a.clsOf(o)), watched = !!this.chained?.has(o);
    if (taken || watched) guard().builtinVoid('__Porffor_object_guardNames', [ { av: ANY, rep: 'box', code: at }, this.guardList(taken?.names ?? [], taken?.chain, watched) ]);
  };
  // all functions of the language share a list, those the program itself gives names have their own
  E.guardNatives = function (guard) {
    const { classes } = this.a, bare = new Set([ ...this.a.bare ].filter(k => isBot(this.a.wildSlot(k).av)));
    if (!bare.size) return;
    this.bare = this.guardList([ ...bare ]).code;
    for (const c of classes) if (c.realm && c.kind === 'native' && c.single) {
      const own = new Set([ ...c.fields.values() ].filter(f => f.runtime && f.exists).map(f => f.name).concat([ ...this.a.it.touched.get(c.single) ?? [] ]));
      if (!own.size && !c.anyName) continue;
      const b = guard();
      b.builtinVoid('__Porffor_object_guardNames', [ b.builtin('__Porffor_object_underlying', [ b.gen(this.realmNode(c.single)) ], OBJECT), this.guardList(c.anyName ? [] : [ ...bare ].filter(x => !own.has(x))) ]);
    }
  };
  E.finish = function () {
    const st = this.start;
    if (!st) return;
    for (const [ at, x ] of st.wides ?? []) st.link.line(`((struct { jsval v; }*)P(IMG + ${at}, 0))->v = ${unpacked(this.conv(x, 'box'))};`);
    let s = '';
    if (this.uncaught) s = `porf_typed_text = ${this.uncaught};\n`;
    if (this.prints) s += `porf_typed_copy = ${this.prints};\n`;
    for (const b of [ st.make, st.link, st.protos, st.plans, st.fill, st.guard ]) if (b) { b.end(''); s += `\x01F${b.f.index}\x01();\n`; }
    if (this.bare) s += `porf_bare = ${this.bare};\n`;
    this.entry.text = this.entry.text.replace(/goto Lb0;$/, () => `${s}goto Lb0;`);
  };
  B.finishProgram = function () {
    this.line('L_end:;');
    this.flush();
    this.f.body.push(this.link.jobs);
  };

  B.general = function (i) {
    const v = n => this.val(i.a[n]), give = node => this.give(i, node);
    const done = r => this.assign(i, r);
    switch (i.op) {
      case 'delete': {
        const { sym } = this.av(i.a[1]), k = constOf(this.av(i.a[1])), key = sym ? symbolName(sym) : k ? String(k.v) : null;
        this.split(v(0), o => {
          this.dispatch(o.av.o, o.code, c => {
            const f = this.a.field(c, key);
            return !f.exists || !f.stored || this.layout.isConst(this.a.lookup(c, key)) ? { text: '', v: null } : { text: 'g' + this.layout.group(f).id, v: f };
          }, f => { if (f) this.store(f, o.code, this.layout.group(f).off, this.em.constV(undefined)); });
          done(this.em.constV(true));
        }, o => done(this.gen({ type: 'UnaryExpression', operator: 'delete', prefix: true, argument: memberAt(this.operand(o), this.operand(v(1))) })));
        return;
      }
      case 'in': {
        const { sym } = this.av(i.a[0]), k = constOf(this.av(i.a[0])), key = sym ? symbolName(sym) : k ? String(k.v) : null;
        if (this.a.numbers(this.av(i.a[0])) && v(1).av.o.every(x => x.kind === 'array')) return this.split(v(1), o => this.hasIndex(o, v(0), done), o => give({ type: 'BinaryExpression', operator: 'in', left: this.operand(v(0)), right: this.operand(o) }));
        return this.split(v(1), o => this.dispatch(o.av.o, o.code, c => { const yes = this.a.contains(c, key); return { text: String(yes), v: yes }; }, yes => done(this.em.constV(yes))),
          o => give({ type: 'BinaryExpression', operator: 'in', left: this.operand(v(0)), right: this.operand(o) }));
      }
      case 'defprop': return this.define1(v(0), i.x, v(1));
      case 'defmethod': return this.defMethod(v(0), literal(i.x.key), v(1), i.x);
      case 'class': return this.makeClass(i);
      case 'protoof': return this.split(v(0), o => this.dispatch(o.av.o, o.code, c => this.source(c, 'prototype', o.code), r => done(r)), o => give(member(this.operand(o), 'prototype')));
      case 'callspread': {
        const list = this.handed(i.a[2]);
        if (!i.x.on) return this.callList(i, v(0), v(1), list, done);
        return list.av.f === ARGS && !this.c.argcs ? this.callValue(i, v(0), v(1), this.spread(list, v(0).av), done) : this.callList(i, v(0), v(1), this.applied(list), done);
      }
      case 'newspread': {
        const f = v(0), list = this.handed(i.a[1]);
        if (list.av.o.every(isTyped) && f.av.o.every(isTyped) && !(f.av.f & O) && f.av.o.length) {
          return this.dispatch(f.av.o, this.em.conv(f, 'ref'), c => ({ text: String(c.id), v: c }), c => this.constructWith(i, c, { ...f, av: objOf(c, c.single) }, [], done, { list }));
        }
        return give({ type: 'NewExpression', callee: this.operand(f), arguments: this.spreadOf(list) });
      }
      case 'super': case 'superspread': return this.superCall(i);
      case 'rt': return this.helperOp(i, i.x.name);
      case 'await': case 'yield': case 'yieldstar': case 'genstart': return this.suspend(i);
      case 'rawc': return this.rawC(i);
    }
    throw new Error('emit ' + i.op);
  };
  B.define1 = function (o, key, v, flags = null) {
    this.split(o, o => this.dispatch(o.av.o, o.code, c => {
      const f = this.a.field(c, key);
      if (!f.stored || this.layout.isConst(this.a.lookup(c, key))) return { text: '', v: null };
      return { text: 'g' + this.layout.group(f).id, v: f };
    }, f => { if (f) this.store(f, o.code, this.layout.group(f).off, v); }), o => flags !== null ? this.genVoid(callOf(ident('__Porffor_object_define'), [ this.operand(o), literal(key), this.operand(v), literal((flags[1] === '1' ? 0b1000 : 0) | (flags[0] === '1' ? 0b0100 : 0) | (flags[2] === '1' ? 0b0010 : 0)) ])) : this.builtinVoid(isPrivate(key) ? '__Porffor_private_define' : '__Porffor_object_expr_init', [ o, isSymbolName(key) ? this.em.constV(symbolOf(key)) : this.em.constV(key), v ]));
  };
  B.defMethod = function (o, key, f, { kind, e }) {
    if (kind !== 'get' && kind !== 'set' && key.type === 'Literal' && o.av.o.some(isTyped)) return this.define1(o, key.value, f);
    const hidden = key.type === 'Literal' && isPrivate(key.value);
    this.split(o, () => {}, o => {
      if (hidden && kind !== 'get' && kind !== 'set') return this.builtinVoid('__Porffor_private_define', [ o, this.em.constV(key.value), f ]);
      if (hidden) return this.builtinVoid('__Porffor_private_accessor', [ o, this.em.constV(key.value), f, this.em.constV(kind === 'set') ]);
      this.builtinVoid(`__Porffor_object_${e ? 'expr' : 'class'}_${kind === 'get' || kind === 'set' ? kind : e ? 'init' : 'method'}`, [ o, key.type === 'Literal' ? this.em.constV(isSymbolName(key.value) ? symbolOf(key.value) : key.value) : key, f ]);
    });
  };
};
