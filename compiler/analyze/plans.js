import { constOf, isPrivate, isSymbolName } from './value.js';

// the names objects of a class have from its constructors on, in the order they get them, as long as every way through the constructors
// gives the same. guesses: the runtime sees which objects really have them, and gives their shapes numbers kept for the class,
// see porf_plan_step. objects of what extends it have numbers in the same range, so one comparison tells where all those names are

export const ACCESSOR = 0b0001, WRITABLE = 0b1000;
const PLAIN = 0b1110, HIDDEN = 0b11000;
const MOST = 120; // names
// numbers for each class: its objects as they are made, then those given more names. caches go by the last three bits, which are others for
// the next class with this many
export const OWN = 9;
const NUMBERS = 24000;

const rootOf = v => { while (v.op === 'refine' || v.op === 'tdz') v = v.a[0]; return v; };
const meet = (x, y) => {
  if (!x || x === y) return y;
  if (!y) return x;
  let n = 0;
  while (n < x.names.length && n < y.names.length && x.names[n].name === y.names[n].name && x.names[n].flags === y.names[n].flags) n++;
  const all = n === x.names.length && n === y.names.length;
  return { names: all ? x.names : x.names.slice(0, n), open: all && x.open && y.open };
};
const same = (x, y) => x === y || !!x && !!y && x.open === y.open && x.names.length === y.names.length;

export class Plans {
  // hashOf: null for names shapes don't know by their text
  constructor(a, hashOf) {
    this.a = a;
    this.hashOf = hashOf;
    this.of = new Map(); // by the class of the constructor
    this.list = [];
    this.numbers = 0;
    this.versions = new Map();
    for (const c of a.clones.values()) if (c.ssa && c.reach[0]) { const had = this.versions.get(c.cls); if (!had || c.generic && !had.generic) this.versions.set(c.cls, c); }
    this.members = new Map();
    const made = [];
    for (const c of a.classes) if (c.kind === 'func' && c.fn.cls && !c.realm) {
      const { fn } = c;
      if (fn.constructs) { if (a.classOfNode(fn.cls) === c) made.push(c); continue; }
      if (fn.isStatic) continue;
      const l = this.members.get(fn.cls) ?? new Map(), name = fn.name.replace(/#m[0-9a-z]+$/, '');
      if (!l.has(name)) l.set(name, c);
      this.members.set(fn.cls, l);
    }
    for (const c of made) this.plan(c);
    this.number();
  }
  // what a class or what it extends has under a name: a method, or 'get x' and 'set x'
  member(c, name) {
    for (const seen = new Set(); c && !seen.has(c); c = this.a.parentOf(c)) { seen.add(c); const f = this.members.get(c.fn.cls)?.get(name); if (f) return f; }
    return null;
  }
  plan(c) {
    if (this.of.has(c)) return;
    this.of.set(c, null);
    this.made = c;
    const v = this.versions.get(c), r = v && this.through(v, { names: [], open: true }, new Set());
    if (r && !this.foreign) this.of.set(c, { cls: c, names: r.names, whole: r.open, parent: null, kids: [], lo: 0, own: 0, n: 0, at: -1, met: false, used: false, given: false, methods: new Map(), direct: new Map() });
    this.foreign = false;
  }
  // what the object being made has after a function that was called on it or constructs it
  through(c, before, active) {
    const { ssa } = c, { fn } = c;
    if (active.has(c) || fn.async || fn.generator) return before;
    active.add(c);
    const out = new Map(), selfs = new Set(), isSelf = v => { const r = rootOf(v); return r.op === 'this' || selfs.has(r); };
    const shut = s => s.open ? { names: s.names, open: false } : s;
    const add = (s, name, flags) => {
      if (!s.open || s.names.some(x => x.name === name)) return s;
      return s.names.length < MOST && !isSymbolName(name) && this.hashOf(name) !== null ? { names: [ ...s.names, { name, flags } ], open: true } : shut(s);
    };
    const call = (f, s) => { const v = this.versions.get(f); return v ? this.through(v, s, active) : s; };
    const set = (s, name) => {
      if (isPrivate(name)) return s;
      const f = this.member(this.made, 'set ' + name);
      return f ? call(f, s) : this.member(this.made, 'get ' + name) ? s : add(s, name, PLAIN);
    };
    const only = v => { const x = c.vals[v.id]; return x?.o?.length === 1 && !x.f ? x.o[0] : null; };
    const keyIn = v => { const k = constOf(c.vals[v.id]); return k && (typeof k.v === 'string' || typeof k.v === 'number') ? String(k.v) : null; };
    // what a property descriptor written in place says
    const flagsOf = d => {
      if (d?.op !== 'object' || d.x.keys.some(k => typeof k !== 'string')) return null;
      let r = 0;
      for (const [ n, k ] of d.x.keys.entries()) {
        if (k === 'get' || k === 'set') r |= ACCESSOR;
        const bit = { configurable: 0b0010, enumerable: 0b0100, writable: 0b1000 }[k];
        if (!bit) continue;
        const x = constOf(c.vals[d.a[n].id]);
        if (!x) return null;
        if (x.v) r |= bit;
      }
      return r;
    };
    const define = (s, name, d) => { const flags = flagsOf(d); return name === null || flags === null ? shut(s) : add(s, name, flags); };
    let end, again = true;
    while (again) {
      again = false;
      for (const b of ssa.blocks) {
        if (!c.reach[b.id]) continue;
        let s = b.id === 0 ? before : undefined;
        b.preds.forEach((p, n) => { if (c.edges[b.first + n] && out.has(p)) s = meet(s, out.get(p)); });
        if (!s) continue;
        for (const i of b.ins) {
          switch (i.op) {
            case 'setprop': if (isSelf(i.a[0])) s = set(s, i.x); break;
            case 'defprop': if (isSelf(i.a[0])) s = add(s, i.x, isPrivate(i.x) ? HIDDEN : PLAIN); break;
            case 'defmethod': if (isSelf(i.a[0])) s = i.x.kind === 'get' || i.x.kind === 'set' ? shut(s) : add(s, i.x.key, HIDDEN); break;
            case 'setelem': if (isSelf(i.a[0])) { const k = keyIn(i.a[1]); s = k === null ? shut(s) : set(s, k); } break;
            case 'super': case 'superspread': {
              const f = only(i.a[0]);
              if (f?.kind !== 'func' || !f.fn.constructs) { this.foreign = true; active.delete(c); return before; }
              selfs.add(i);
              s = call(f, s);
              break;
            }
            case 'call': {
              if (!i.a[1] || !isSelf(i.a[1])) break;
              const from = rootOf(i.a[0]), k = from.op === 'rt' && from.x.name === 'superget' ? keyIn(from.a[2]) : null, f = k !== null ? this.member(this.a.parentOf(this.a.classOfNode(fn.cls)), k) : only(i.a[0]);
              if (f?.kind === 'func') s = call(f, s);
              break;
            }
            case 'callm': {
              if (isSelf(i.a[0])) { const f = typeof i.x.key === 'string' && this.member(this.made, i.x.key); if (f) s = call(f, s); break; }
              if (!i.a[1] || !isSelf(i.a[1]) || only(i.a[0]) !== this.a.clsOf(this.a.realm.globals.get('Object'))) break;
              const d = i.a[i.a.length - 1];
              if (i.x.key === 'defineProperty' && i.a.length === 4) s = define(s, keyIn(i.a[2]), d);
                else if (i.x.key === 'defineProperties') { if (d.op !== 'object') s = shut(s); else for (const [ n, k ] of d.x.keys.entries()) s = define(s, typeof k === 'string' ? k : null, d.a[n]); }
                else if (i.x.key === 'assign') { if (d.op !== 'object' || i.a.length > 3) s = shut(s); else for (const k of d.x.keys) s = typeof k === 'string' ? set(s, k) : shut(s); }
              break;
            }
            case 'rt': if (i.x.name === 'defelem' && isSelf(i.a[0])) s = shut(s); break;
            case 'ret': end = meet(end, s); break;
          }
        }
        if (!same(out.get(b), s)) { out.set(b, s); again = true; }
      }
    }
    active.delete(c);
    return end ?? before;
  }
  number() {
    const all = [ ...this.of.values() ].filter(Boolean);
    for (const p of all) {
      const up = this.of.get(this.a.parentOf(p.cls));
      if (!up || !all.includes(up) || up.names.some((x, n) => x.name !== p.names[n]?.name || x.flags !== p.names[n].flags)) continue;
      p.parent = up;
      up.kids.push(p);
    }
    if (all.length * (OWN + 1) > NUMBERS) return;
    let next = 4;
    const give = p => {
      if (next % 8 === 0) next++;
      p.lo = next;
      next += OWN;
      p.own = OWN;
      p.at = this.list.push(p) - 1;
      for (const k of p.kids) give(k);
      p.n = next - p.lo;
    };
    for (const p of all) if (!p.parent) give(p);
    this.numbers = next - 4;
  }
}
