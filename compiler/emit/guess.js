// objects nobody follows that most likely are of a class whose names are known ahead (analyze/plans.js): one comparison of the number of
// their shape tells, then fields are at constant places and methods are called directly
import { Plans, OWN, ACCESSOR, WRITABLE } from '../analyze/plans.js';
import { ANY, objOf } from '../analyze/value.js';
import { TYPES } from '../types.js';
import { hashOf } from './general.js';

// a method that is another one in up to this many places among the classes extending one is still told apart where it is called
const APART = 3;

const valueAt = i => 8 + i * 8 + (i & ~7), typeAt = i => i + (i & ~7) * 8;
const rootOf = v => { while (v.op === 'refine' || v.op === 'tdz') v = v.a[0]; return v; };

export default (Body, Emitter) => {
  const B = Body.prototype, E = Emitter.prototype;
  E.findPlans = function () {
    const { a } = this;
    if (this.main || !Prefs.names || !a.classes.some(c => c.kind === 'func' && c.fn.cls && c.fn.constructs && c.loose && !c.realm)) return;
    const plans = new Plans(a, hashOf);
    if (!plans.numbers) return;
    this.plans = plans;
    this.kept = new Map();
    this.chained = new Set(); // the prototypes planned classes inherit from
    for (const p of plans.list) {
      const o = p.cls.single?.props.get('prototype')?.v;
      if (o?.kind !== 'object' || !a.clsOf(o).loose || a.clsOf(o).realm) continue;
      p.proto = o;
      for (let q = o; q && !this.chained.has(q); q = q.proto) this.chained.add(q);
      for (let q = p; q && !q.met; q = q.parent) q.met = true;
    }
  };
  // [ first number, how many, names, [ hash, address, flags ] of each ]
  E.planTable = function (b, p) {
    return `{ ${[ `${p.lo}u`, `${p.own}u`, `${p.names.length}u`, ...p.names.flatMap(x => [ `${hashOf(x.name) >>> 0}u`, `(u32)${b.pointerOf(this.constV(x.name))}`, `${x.flags}u` ]) ].join(', ')} }`;
  };
  // those some code asks for, and what extends them. whether there were new ones
  E.registerPlans = function (open) {
    let any = false;
    for (const p of this.plans?.list ?? []) {
      let q = p;
      while (q && !q.used) q = q.parent;
      if (!q || !p.proto || p.given) continue;
      p.given = any = true;
      for (const x of [ 'shapePlan', 'shapeTwin' ]) this.link.include('__Porffor_object_' + x);
      const b = open();
      b.line(`{ static const u32 of[] = ${this.planTable(b, p)}; porf_plan_class(up_obj(${this.static(p.proto)}), ${p.at + 1}u, of); }`);
    }
    return any;
  };
  // the function objects of a class have under a name from what they inherit from: a method, or what gets or sets it, null when there is
  // none. that it is another one later is seen by the runtime, see porf_plan_lost, but for those that were taken to stay (sure)
  E.keptFunction = function (p, k, kind) {
    const key = kind + ' ' + k;
    if (p.methods.has(key)) return p.methods.get(key);
    const { a } = this, half = kind === 'method' ? 'v' : kind;
    let r = null, sure = true;
    if (!p.names.some(x => x.name === k)) for (let o = p.proto; o; o = o.proto) {
      const q = a.clsOf(o), f = q.fields.get(k), has = o.props.get(k);
      if (q.realm || !q.loose || q.single !== o) break;
      if (!has) { sure = false; continue; }
      const x = has[half]?.kind === 'function' ? a.clsOf(has[half]) : null, { fn } = x ?? {};
      if (!fn || fn.async || fn.generator || fn.constructs || !a.genericClone(x)) break;
      this.genericOf(x);
      const { sig } = a.genericClone(x);
      if (!sig.params.some(y => y.kind === 'rest' || y.kind === 'all')) r = { x, o: has[half], sig, sure: sure && !!f?.method && a.stays(q, f, a.read(f)) };
      break;
    }
    p.methods.set(key, r);
    return r;
  };
  // what a call of a method of objects of a class runs: for which numbers which function, the most usual apart. null when that isn't known
  E.directly = function (p, k, kind = 'method') {
    const key = kind + ' ' + k;
    if (p.direct.has(key)) return p.direct.get(key);
    const all = this.plans.list.filter(q => { while (q && q !== p) q = q.parent; return !!q; }).filter(q => q.proto), found = all.map(q => this.keptFunction(q, k, kind));
    let r = null;
    if (found.some(Boolean)) {
      const runs = [], count = new Map();
      all.forEach((q, n) => { const f = found[n], o = f?.o ?? null, last = runs.at(-1); if (last?.o === o) last.end = q.lo + q.own; else runs.push({ ...f, o, lo: q.lo, end: q.lo + q.own }); });
      for (const x of runs) if (x.o) count.set(x.o, (count.get(x.o) ?? 0) + 1);
      // those with something else of their own there go the usual way
      const most = [ ...count ].reduce((x, y) => y[1] > x[1] ? y : x)[0], others = runs.filter(x => x.o !== most);
      if (others.length <= APART) r = { apart: others.filter(x => x.o), but: others.filter(x => !x.o), most: runs.find(x => x.o === most), sure: found.every(x => !x || x.sure) };
    }
    p.direct.set(key, r);
    return r;
  };

  // the class an object is most likely of
  B.guessOf = function (v) {
    const { plans } = this.em, { fn } = this.c;
    if (!plans || this.once()) return null;
    v = rootOf(v);
    if (v.op !== 'this' || !fn.cls || fn.isStatic || fn.constructs) return null;
    const p = plans.of.get(this.a.classOfNode(fn.cls));
    return p?.met ? p : null;
  };
  // where a field is in every object of the class, -1 when that isn't known
  B.placeIn = function (p, k, write) {
    const i = p.names.findIndex(x => x.name === k);
    return i === -1 || p.names[i].flags & ACCESSOR || write && !(p.names[i].flags & WRITABLE) ? -1 : i;
  };
  const KINDS = { callm: 'method', getprop: 'get', setprop: 'set' };
  B.guessable = function (p, i) { const k = i.op === 'callm' ? i.x.key : i.x; return this.placeIn(p, k, i.op === 'setprop') !== -1 || !!this.em.directly(p, k, KINDS[i.op]); };
  B.inGuess = function ({ n, guess }) { return `(u32)(*(const u16*)(MEM + lo${n} + 6u) - ${guess.lo}u) < ${guess.n}u`; };
  B.guessed = function (l, k) { const i = this.placeIn(l.guess, k); return [ `*(f64*)(lv${l.n} + ${valueAt(i)})`, `lv${l.n}[${typeAt(i)}]` ]; };
  B.lookUpGuess = function (l, of) {
    const { n, guess, table } = l, first = `porf_looks + *(const u32*)(MEM + ${l.site} + 40u)`;
    if (of) { const o = this.jv(this.val(of)), x = /^\w+$/.test(o) ? o : this.temp('jsval', o); this.line(`lo${n} = ${x}.type == ${TYPES.object} ? (u32)${x}.val : 0u;`); }
    if (!table) this.line(`le${n} = LIKELY(${this.inGuess(l)}) || porf_plan_settle(lo${n}, ${guess.lo}u, ${guess.n}u) ? NULL : porf_looks;`);
    else {
      this.line(`if (LIKELY(${this.inGuess(l)})) le${n} = NULL;`);
      this.line(`else { ${of ? '' : `if (le${n} == NULL) `}le${n} = ${first}; if (UNLIKELY(*(const u32*)le${n} != *(const u16*)(MEM + lo${n} + 6u))) { le${n} = porf_look_guessed(lo${n}, lk${n}, ${guess.lo}u, ${guess.n}u); if (le${n} == porf_looks) lo${n} = 0u; } }`);
    }
    this.line(`lv${n} = MEM + *(const u32*)(MEM + lo${n} + 12u);`);
  };
  // once anything can have run
  B.guessAgain = function (l) {
    const { n, guess, table } = l;
    this.line(`{ const porf_looked now = porf_guess_still(le${n}, lo${n}, ${table ? `lk${n}` : 'NULL'}, ${guess.lo}u, ${guess.n}u); le${n} = now.e; lv${n} = now.v; }`);
  };
  // other: the usual way, its result as a jsval
  B.callGuess = function (l, k, self, vals, on, other) {
    const { n, guess } = l, out = this.temp('jsval', 'JV_UNDEFINED'), d = this.placeIn(guess, k) === -1 ? this.em.directly(guess, k) : null;
    const usual = () => this.line(`${out} = ${this.jv(this.seldom(other))};`);
    const looked = () => {
      if (!l.table) return usual();
      const m = this.lookedMethod(l, k);
      this.line(`if (${m.code}.type == ${TYPES.function}) {`);
      this.line(`${out} = ${this.jv(this.seldom(() => this.callFound(m, k, self, vals, ANY, on)))};`);
      this.line('} else {');
      usual();
      this.line('}');
    };
    if (!d) {
      const [ value, type ] = this.guessed(l, k);
      this.line(`if (LIKELY(le${n} == NULL && ${type} == ${TYPES.function})) {`);
      const f = this.temp('jsval', `porf_box(${value}, ${TYPES.function})`);
      this.line(`${out} = ${this.jv(this.callFound({ av: ANY, rep: 'jv', code: f }, k, self, vals, ANY, on))};`);
    } else {
      this.line(`if (LIKELY(${this.stillSo(l, k, d)})) {`);
      this.direct(l, d, self, vals, out);
    }
    if (l.table) { this.line(`} else if (le${n} != NULL) {`); looked(); }
    this.line('} else {');
    usual();
    this.line('}');
    return { av: ANY, rep: 'jv', code: out };
  };
  // in an object of the class what it inherits is called directly
  const within = (n, x) => `(u32)(*(const u16*)(MEM + lo${n} + 6u) - ${x.lo}u) < ${x.end - x.lo}u`;
  B.stillSo = function ({ n }, k, d) { return `le${n} == NULL${d.sure ? '' : ` && porf_lost[${this.em.watch(k)}] == 0`}${d.but.map(x => ` && !(${within(n, x)})`).join('')}`; };
  B.direct = function ({ n }, d, self, vals, out) {
    this.line([ ...d.apart.map(x => `if (${within(n, x)}) ${out} = ${this.directCall(x, self, vals)};\nelse `), `${out} = ${this.directCall(d.most, self, vals)};` ].join(''));
  };
  // what only gives back a field objects of the class have
  B.onlyReads = function (p, d) {
    if (d.apart.length || d.but.length) return null;
    const { ssa } = this.em.a.genericClone(d.most.x), ins = ssa.blocks.flatMap(b => b.ins), [ of, get, ret ] = ins.filter(i => i.op !== 'const');
    return ssa.blocks.length === 1 && ret?.op === 'ret' && ins.at(-1) === ret && ins.filter(i => i.op !== 'const').length === 3 && of.op === 'this' && get.op === 'getprop' && get.a[0] === of && ret.a[0] === get && this.placeIn(p, get.x) !== -1 ? get.x : null;
  };
  B.directCall = function ({ x, o, sig }, self, vals) {
    const e = x.env, given = { env: () => e && this.em.layout.dynamic(e) ? `IMG + ${this.em.image.env(e)}` : '0', self: () => this.em.conv({ av: objOf(x, o), rep: 'box', code: this.em.literal(objOf(x, o), 'box') }, 'jv'), this: () => self.code };
    return `${sig.call}(${sig.params.map(q => q.kind === 'arg' ? vals[q.n]?.code ?? 'JV_UNDEFINED' : given[q.kind]?.() ?? 'JV_UNDEFINED').join(', ')})`;
  };
  // the number of a name methods are called directly by though nothing refuses to change them
  E.watch = function (k) {
    if (!this.kept.has(k)) this.kept.set(k, this.kept.size);
    return this.kept.get(k);
  };
  E.planned = function () {
    return this.plans?.list.some(p => p.given) ? { classes: this.plans.list.length, numbers: this.plans.numbers, own: OWN, kept: [ ...this.kept.keys() ].map(k => hashOf(k) >>> 0) } : null;
  };
};
