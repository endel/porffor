// a property read again from the same object, with nothing in between that could have changed it, isn't looked up again:
// this.x * this.x, body.position[0] and then body.position[1]. Works on a finished function's IR.
// What may run other code (a getter, a valueOf, any call) clears a flag where it does, so only the paths that did look
// the property up again. Of what is made in place, only icSet's stores change a property of an object that was there
// before (markStore); the rest write new objects, environments and elements. In place: body's lists are changed.
// An array's elements likewise: where they are and how many (PORF_OPEN) is asked once for a[0], a[1], a[2] and out[0] =,
// and once for a loop that calls none of the program's functions. Only calls, and a store past the room, change it.
import { K, T, FX, nKind, nType, nFx, isIrNode, N_A, N_B, N_C, Local, Assign, Select, Const, Call, Bin, Un, If, Convert, JvIsNum, JvNum, Load } from './ir.js';
import { TYPES } from './types.js';

const off = !!process.env.PORF_NO_REREADS, check = !!process.env.PORF_REREADS_CHECK, noRooms = off || !!process.env.PORF_NO_ROOMS;
let reads = new WeakMap(), stores = new WeakMap(), elements = new WeakMap();

const keyId = ptr => nKind(ptr) === K.Const || nKind(ptr) === K.DataRef ? nKind(ptr) + ':' + ptr[N_A] : null;
const named = o => nKind(o) === K.Local || nKind(o) === K.Global;
// node: the value of property key (its string's address) of o; or the statement that stores v there
export const markRead = (node, o, key) => { const id = keyId(key); if (!off && id != null && named(o)) reads.set(node, { o, id }); return node; };
export const markStore = (node, o, key, v) => { const id = keyId(key); if (!off && node != null) stores.set(node, { o: named(o) ? o : null, id, v }); return node; };
// a statement that stores more than one: these properties of any object, or whatever it may be
export const markStores = (node, keys = null) => { if (!off && node != null) stores.set(node, { o: null, id: null, ids: keys?.map(keyId) }); return node; };
// blocks that something from elsewhere jumps to the end of: what was looked up before them was not on that way
export const joined = new WeakSet();

const pure = x => (nFx(x) & (FX.call | FX.writeLocal)) === 0;
// node: the statement that reads element index (an i64) of o into res, or stores v there (and in res, when there is one).
// twoWays: it is an if whose else does it for any o, only slower for an array. after: what follows an element read here
export const markElement = (node, o, index, res, v = null, twoWays = false, after = null) => {
  if (!noRooms && node != null && named(o) && pure(index) && (v == null || pure(v))) elements.set(node, { o, index, res, v, kind: '', twoWays, after });
};
// o: a typed array of that type; inRange(where its data is): the statements that do it for an index in range. fixed: it
// has a length of its own, so what the statement does for one out of range is all that is left
export const markTyped = (node, o, index, type, inRange, fixed = false) => {
  if (!noRooms && node != null && named(o) && pure(index)) elements.set(node, { o, index, kind: type, inRange, fixed });
};
const opened = (e, o = e.o) => Call(e.kind !== '' ? 'PORF_OPEN_TYPED' : e.stores ? 'PORF_OPEN_STORES' : 'PORF_OPEN', [ e.seen, o, ...(e.kind === '' ? [] : [ Const(T.i32, e.kind) ]) ], T.u32);

// of the runtime's functions, those that run no JavaScript and change no property
const quietCalls = new Set([ 'porf_box', 'porf_box_num', 'porf_bits_to_f64', 'porf_str_eq', 'porf_str_is', 'porf_str_append', 'porf_str_seal', 'porf_type_has_underlying', 'porf_ic_count', 'porf_math_pow', 'porf_env_new', 'porf_fn_new', 'porf_arr_new', 'porf_arr_clone_static', 'porf_ta_load', 'porf_ta_store', 'porf_num_at', 'porf_num_ok', 'porf_num_both', 'porf_num_put', 'porf_object_at', 'porf_place_at', 'porf_types_are', 'porf_types_numbers', 'PORF_KEEP' ]);
const quiet = f => typeof f === 'string' && (quietCalls.has(f) || f.startsWith('porf_math_'));

// a value that is a number whenever the tests returned hold; null when that can't be told
const numberIf = n => {
  if (nType(n) !== T.jsval) return (nFx(n) & FX.call) === 0 ? [] : null;
  switch (nKind(n)) {
    case K.Const: return [];
    case K.Local: return [ JvIsNum(n) ];
    case K.Box: return nKind(n[N_B]) === K.Const && n[N_B][N_A] === TYPES.number && (nFx(n) & FX.call) === 0 ? [] : null;
    case K.Add: { const a = numberIf(n[N_A]), b = a && numberIf(n[N_B]); return b && [ ...a, ...b ]; }
  }
  return null;
};

// (a variable of whole numbers is kept as one)
const asNum = v => nType(v) === T.jsval ? JvNum(v) : nType(v) === T.f64 ? v : Convert(T.f64, v);

// a relation of two values at hand tests for numbers itself: its tests, for the flag to be cleared only where they fail
const relationTests = n => {
  if (nKind(n) !== K.Cmp || !n[N_C]) return null;
  for (const x of [ n[N_A], n[N_B] ]) if (!pure(x) || ![ K.Local, K.Const, K.Box ].includes(nKind(x))) return null;
  const a = numberIf(n[N_A]), b = a && numberIf(n[N_B]);
  return b && a.length + b.length > 0 ? [ ...a, ...b ] : null;
};

// ownCall(function's index): one of the program's functions, not a builtin's slow path
export const shareReads = (func, body, ownCall) => {
  if (off || func.generator || func.async || func._feedbackPlan) return;

  const sure = Local('#sure', T.i32);
  let pos, plan = null, ids = 0;
  const entries = [], byId = new Map();
  // reads through a value that was itself kept: it stays live until them, or two objects could go by its id
  const through = id => { for (let e = byId.get(id); e; e = byId.get(e.base)) e.last = pos - 1; };
  const entry = (at, base, key) => { const e = { def: at, last: at, uses: new Set(), id: ++ids, base }; entries.push(e); byId.set(e.id, e); top().seen.set(key, e); return e; };
  // open blocks, innermost last: what each has read (value id : property -> entry), and the locals set in it
  let open, vn;
  const top = () => open[open.length - 1];
  const idOf = o => { const name = nKind(o) + ':' + o[N_A]; let id = vn.get(name); if (id === undefined) vn.set(name, id = ++ids); return id; };
  // the loops around, and how many arms of the innermost one's body
  const loops = [];
  const setLocal = (name, id) => { if (id == null) vn.delete(name); else vn.set(name, id); top().set.add(name); for (const l of loops) l.sets.add(name); };
  const find = key => { for (let i = open.length - 1; i >= 0; i--) { const e = open[i].seen.get(key); if (e) return e; } return null; };
  const dropAll = () => { for (const b of open) b.seen.clear(); vn.clear(); for (const l of loops) l.calls = true; };
  const dropKey = id => { for (const b of open) for (const k of b.seen.keys()) if (k.endsWith('.' + id)) b.seen.delete(k); };
  const block = fn => {
    open.push({ seen: new Map(), set: new Set() });
    fn();
    for (const name of open.pop().set) { vn.delete(name); if (open.length) top().set.add(name); }
  };

  // what an expression does: the marked reads in it, and calls that may run anything
  const scan = (n, out) => {
    if (!Array.isArray(n)) return;
    if (!isIrNode(n)) { for (const x of n) scan(x, out); return; }
    if (reads.has(n)) { out.reads.push(n); return; }
    if ((nFx(n) & (FX.call | FX.writeLocal)) === 0) return;
    const kind = nKind(n);
    if (kind === K.Select || (kind === K.Bin && (n[N_A] === '&&' || n[N_A] === '||'))) {
      const was = out.maybe;
      scan(kind === K.Select ? n[N_A] : n[N_B], out);
      out.maybe = true;
      scan(kind === K.Select ? n[N_B] : n[N_C], out);
      if (kind === K.Select) scan(n[N_C], out);
      out.maybe = was;
      return;
    }
    for (let i = N_A; i < n.length; i++) scan(n[i], out);
    const loud = () => { if (out.maybe) out.slow = true; else out.loud = true; };
    switch (kind) {
      case K.Assign: out.sets.push(nKind(n[N_A]) + ':' + n[N_A][N_A]); return;
      case K.Call: if (!quiet(n[N_A])) { loud(); if (typeof n[N_A] !== 'string' && ownCall(n[N_A])) out.own = true; } return;
      case K.CallDynamic: out.own = true; loud(); return;
      case K.Add: case K.Cmp: { if (relationTests(n)) { out.slow = true; return; } const a = numberIf(n[N_A]), b = a && numberIf(n[N_B]); if (b) out.tests.push(...a, ...b); else loud(); return; }
      case K.Eq: if (!n[N_A]) { const a = numberIf(n[N_B]), b = a && numberIf(n[N_C]); if (b) out.tests.push(...a, ...b); else loud(); } return;
      // in place while the index is below what the array has room for (porf_arr_store)
      case K.ArrSet: case K.ArrSetSloppy: {
        if (pure(n[N_A]) && pure(n[N_B])) out.tests.push(Bin('<', T.i32, Convert(T.i32, n[N_B]), Load('i32', n[N_A], 8))); else loud();
        return;
      }
      case K.Throw: case K.ThrowNew: case K.Await: case K.Yield: case K.StrJoin: case K.RawC: loud(); return;
    }
  };
  const look = n => { const out = { reads: [], tests: [], sets: [], slow: false, loud: false, maybe: false, own: false }; scan(n, out); return out; };

  // calls in an expression, each clearing the flag as it is made
  const clearing = n => {
    if (!Array.isArray(n)) return n;
    if (!isIrNode(n)) { let m = null; for (let i = 0; i < n.length; i++) { const x = clearing(n[i]); if (x !== n[i]) (m ??= n.slice())[i] = x; } return m ?? n; }
    if ((nFx(n) & FX.call) === 0) return n;
    const tests = relationTests(n);
    if (tests) return Select(tests.reduce((m, x) => Bin('&&', T.i32, m, x)), Bin(n[N_C], T.f64, asNum(n[N_A]), asNum(n[N_B])), Call('PORF_DROP', [ sure, n ], T.i32));
    let m = null;
    for (let i = N_A; i < n.length; i++) { const x = clearing(n[i]); if (x !== n[i]) (m ??= n.slice())[i] = x; }
    const kind = nKind(n), loud = kind === K.Call ? !quiet(n[N_A]) : kind === K.CallDynamic || kind === K.StrJoin ||
      ((kind === K.Add || kind === K.Cmp) && !(numberIf(n[N_A]) && numberIf(n[N_B]))) || (kind === K.Eq && !n[N_A] && !(numberIf(n[N_B]) && numberIf(n[N_C])));
    return loud && nType(n) !== T.none ? Call('PORF_DROP', [ sure, m ?? n ], nType(n)) : m ?? n;
  };
  const swap = (n, from, to) => {
    if (n === from) return to;
    if (!Array.isArray(n)) return n;
    let m = null;
    for (let i = isIrNode(n) ? N_A : 0; i < n.length; i++) { const x = swap(n[i], from, to); if (x !== n[i]) (m ??= n.slice())[i] = x; }
    return m ?? n;
  };

  // one expression evaluated as a whole (a statement, or a statement's condition): [ statements before, it, statements after ]
  const step = (n, whole) => {
    const at = pos++, w = look(n), only = w.reads.length === 1 && !w.slow && !w.loud && w.tests.length === 0 ? w.reads[0] : null;
    let target = null;
    if (plan === null) {
      if (only) {
        const { o, id } = reads.get(only), base = idOf(o), key = base + '.' + id;
        let e = find(key);
        if (e) e.uses.add(e.last = at); else e = entry(at, base, key);
        through(base);
        target = e.id;
      }
      if (w.loud) top().seen.clear();
      if (loops.length > 0 && (w.own || (w.loud && loops[loops.length - 1].arms === 0))) loops[loops.length - 1].calls = true;
      for (const name of w.sets) setLocal(name, null);
      if (nKind(n) === K.Assign && isIrNode(n[N_A])) {
        const name = nKind(n[N_A]) + ':' + n[N_A][N_A], v = n[N_B];
        setLocal(name, v === only ? target : nKind(v) === K.Local && nType(v) === T.jsval && nType(n[N_A]) === T.jsval ? idOf(v) : null);
      }
      return null;
    }
    const e = plan.defs.get(at), u = plan.uses.get(at), before = [], after = [];
    if (!e && !u && !plan.live[at]) return null;
    if (e && !plan.live[at]) before.push(Assign(sure, Const(T.i32, 1)));
    for (const t of w.tests) before.push(Assign(sure, Bin('&', T.i32, sure, t)));
    let m = n;
    if (u) {
      const read = clearing(only);
      m = swap(n, only, check ? Call('porf_reread_same', [ sure, u.seen, read ], T.jsval) : Select(sure, u.seen, read));
    } else m = clearing(n);
    if (e) {
      if (nKind(n) === K.Assign && n[N_B] === only && nKind(n[N_A]) === K.Local) after.push(Assign(e.seen, n[N_A]));
      else m = swap(n, only, Call('PORF_KEEP', [ e.seen, clearing(only) ], T.jsval));
    }
    if (whole && (w.loud || w.slow) && nType(n) === T.none && nKind(n) === K.Call) after.push(Assign(sure, Const(T.i32, 0)));
    return [ before, m, after ];
  };

  const walk = list => {
    for (let i = 0; i < list.length; i++) {
      const s = list[i];
      if (!isIrNode(s)) { if (Array.isArray(s)) walk(s); else if (plan === null) dropAll(); continue; }
      const put = r => { if (r === null) return; const [ before, m, after ] = r; list.splice(i, 1, ...before, m, ...after); i += before.length + after.length; };
      // the statement with another first expression
      const head = r => { if (r === null) return s; const [ before, m ] = r, t = s.slice(); t[N_A] = m; list.splice(i, 1, ...before, t); i += before.length; return t; };
      const inner = loops[loops.length - 1];
      const arms = (...lists) => { if (inner) inner.arms++; for (const x of lists) if (x) block(() => walk(x)); if (inner) inner.arms--; };
      const el = elements.get(s);
      if (el && !bare.has(s)) {
        const at = pos++, was = [ s ];
        if (plan === null) {
          const base = idOf(el.o), key = base + '.#' + el.kind;
          let e = find(key);
          if (e) e.uses.add(e.last = at); else { e = entry(at, base, key); e.rooms = true; e.kind = el.kind; e.o = el.o; }
          if (el.v) e.stores = true;
          inner?.marks.push({ at, key, base, e, o: el.o, kind: el.kind, stores: el.v != null });
          through(base);
        }
        bare.add(s); arms(was); bare.delete(s);
        const e = plan && (plan.defs.get(at) ?? plan.uses.get(at)), before = [];
        if (!e) { if (plan) { list.splice(i, 1, ...was); i += was.length - 1; } continue; }
        if (plan.defs.has(at)) {
          if (!plan.live[at]) before.push(Assign(sure, Const(T.i32, 1)));
          before.push(Assign(e.room, opened(e)));
        } else {
          // looked at again where a call was made since, for this one alone unless nothing else was kept
          const same = check ? Call('porf_open_same', [ e.seen, e.room, el.o, Const(T.i32, el.kind || TYPES.array), Const(T.i32, e.stores ? 1 : 0) ], T.u32) : e.room;
          before.push(Assign(e.room, Call('PORF_SURE', [ sure, same, opened(e, el.o) ], T.u32)));
          if (plan.live[at] === 1) before.push(Assign(sure, Const(T.i32, 1)));
        }
        if (el.inRange) {
          const inside = Bin('<', T.u64, Convert(T.u64, el.index, 0), Convert(T.u64, e.room, 0));
          if (el.fixed && nKind(was[was.length - 1]) === K.If) was.splice(-1, 1, ...(was[was.length - 1][N_C] ?? []));
          list.splice(i, 1, ...before, If(inside, el.inRange(e.seen), was));
          i += before.length;
          continue;
        }
        // what the quick way leaves of an array's is for the runtime: a hole, or an index out of range
        if (el.twoWays && nKind(was[was.length - 1]) === K.If) was.splice(-1, 1, ...was[was.length - 1][N_C]);
        const quick = Call(el.v ? 'PORF_PUT' : 'PORF_GET', [ el.v ?? el.res, e.seen, e.room, el.index ], T.i32);
        list.splice(i, 1, ...before, el.v && el.res ? If(quick, [ Assign(el.res, el.v) ], was) : If(Un('!', T.i32, quick), was, el.after));
        i += before.length;
        continue;
      }
      switch (nKind(s)) {
        case K.If: {
          const st = stores.get(s), at = st ? pos++ : -1;
          if (st && plan) {
            const e = plan.defs.get(at);
            if (e && !plan.live[at]) { list.splice(i++, 0, Assign(sure, Const(T.i32, 1))); }
            head(step(s[N_A], false)); arms(s[N_B], s[N_C]);
            if (e) list.splice(++i, 0, Assign(e.seen, st.v));
            break;
          }
          head(step(s[N_A], false)); arms(s[N_B], s[N_C]);
          if (st) {
            if (st.ids) st.ids.forEach(dropKey); else if (st.id == null) dropAll(); else dropKey(st.id);
            if (st.id != null && st.o) { const base = idOf(st.o); entry(at, base, base + '.' + st.id); through(base); }
          }
          break;
        }
        case K.Block:
          if (joined.has(s) && plan === null) { dropAll(); for (const l of loops) l.calls = true; }
          if (stores.has(s) && plan === null) dropAll();
          if (s[N_B] == null) walk(s[N_A]); else block(() => walk(s[N_A]));
          break;
        case K.TypeSwitch: {
          const at = pos++, others = s[N_B].map(c => c[1]);
          head(step(s[N_A], false));
          if (others.length === 0) { if (s[N_C]) walk(s[N_C]); break; }
          arms(...others);
          // the default's reads hold after it too: where another case ran, the flag is cleared (at its end, since what the
          // case kept for itself may have set it)
          let kept = [], names = [];
          if (s[N_C]) block(() => { walk(s[N_C]); kept = [ ...top().seen ]; names = [ ...top().set ].map(x => [ x, vn.get(x) ]); });
          if (plan === null) for (const [ key, e ] of kept) { top().seen.set(key, e); (e.split ??= []).push(at); }
          for (const [ name, id ] of names) if (id !== undefined) vn.set(name, id);
          if (plan?.split.has(at)) for (const x of others) x.push(Assign(sure, Const(T.i32, 0)));
          break;
        }
        case K.Loop: {
          const at = pos++;
          if (plan === null) dropAll();
          const loop = { arms: 0, calls: false, sets: new Set(), marks: [] };
          loops.push(loop);
          const once = plan?.loops.get(at);
          block(() => {
            let t = s;
            if (s[N_A]) { const r = step(s[N_A], false); if (r) { t = s.slice(); t[N_A] = r[0].reduceRight((m, x) => Call('PORF_THEN', [ x[N_A], x[N_B], m ], nType(m)), r[1]); list[i] = t; } }
            block(() => walk(s[N_C]));
            if (once) s[N_C].unshift(If(Un('!', T.i32, sure), [ Assign(sure, Const(T.i32, 1)), ...once.map(e => Assign(e.room, opened(e))) ]));
            if (s[N_B]) { const up = [ s[N_B] ]; if (plan === null) for (const b of open) b.seen.clear(); step(s[N_B], false); }
          });
          loops.pop();
          if (once) list.splice(i++, 0, Assign(sure, Const(T.i32, 0)));
          if (plan === null) { if (!loop.calls) openOnce(loop, at); dropAll(); }
          break;
        }
        case K.Try:
          if (plan === null) dropAll();
          arms(s[N_A]); if (plan === null) dropAll();
          arms(s[N_C]); if (plan === null) dropAll();
          break;
        case K.RawC: if (plan === null) dropAll(); break;
        default: {
          const st = plan === null ? stores.get(s) : null;
          put(step(s, true));
          if (st) { if (st.ids) st.ids.forEach(dropKey); else if (st.id == null) dropAll(); else dropKey(st.id); }
        }
      }
    }
  };
  // the elements of what a loop leaves alone, looked at before it and again after what may have changed them: its reads
  // and stores move to that entry, whatever name they go by
  const openOnce = (loop, at) => {
    const once = new Map();
    for (const m of loop.marks) if (!once.has(m.key) && !loop.sets.has(nKind(m.o) + ':' + m.o[N_A])) once.set(m.key, m);
    for (const [ key, { base, o, kind } ] of once) {
      const e = { def: at, last: pos - 1, uses: new Set(), id: ++ids, base, rooms: true, loop: true, o, kind, stores: loop.marks.some(m => m.key === key && m.stores) };
      for (const m of loop.marks) if (m.key === key) { e.uses.add(m.at); m.e.uses.clear(); }
      entries.push(e);
    }
  };
  const bare = new Set();
  const run = () => { pos = 0; open = []; vn = new Map(); block(() => walk(body)); };

  run();
  const used = entries.filter(e => e.uses.size > 0);
  if (used.length === 0) return;
  plan = { defs: new Map(), uses: new Map(), split: new Set(), live: new Uint16Array(pos + 1), loops: new Map() };
  // a finished function's locals are name, type, name, type, …
  const kept = (name, type) => { if (Array.isArray(func.locals)) func.locals.push(name, type); else func.locals[name] ??= { type }; return Local(name, type); };
  kept('#sure', T.i32);
  let k = 0;
  for (const e of used) {
    k++;
    if (e.rooms) { e.seen = kept('#at' + k, T.u32); e.room = kept('#room' + k, T.u32); } else e.seen = kept('#seen' + k, T.jsval);
    if (e.loop) { if (plan.loops.has(e.def)) plan.loops.get(e.def).push(e); else plan.loops.set(e.def, [ e ]); } else plan.defs.set(e.def, e);
    for (const at of e.split ?? []) plan.split.add(at);
    for (const u of e.uses) plan.uses.set(u, e);
    for (let at = e.def + 1; at <= e.last; at++) plan.live[at]++;
  }
  run();
};
