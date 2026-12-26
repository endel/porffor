// Calls that a run of numbers takes in (codegen.js, numberRun): of a function of the program that nothing reassigns, or
// of a class's method, whose body is declarations, assignments, ifs and returns. taken(scope, statement) gives the
// statements that do the same without them: arguments in place of parameters, the receiver in place of this, locals
// under names of their own (_taken). Whether all of it is numbers is numberRun's to say; what it must hold here is the
// order in which things are read and stored.
// Two statements of its own say what the run has to ask first: TakenHeld (a variable has its function by now) and
// TakenMethod (an object's method of that name is this one, of which there is only a guess here)

import { TYPES } from './types.js';

const MOST_NODES = 400, DEEPEST = 4;

const EXPRESSIONS = {
  UnaryExpression: [ 'argument' ], BinaryExpression: [ 'left', 'right' ], LogicalExpression: [ 'left', 'right' ],
  ConditionalExpression: [ 'test', 'consequent', 'alternate' ]
};

// f of each node of x that is no name of a property
const each = (x, f) => {
  if (!x || typeof x !== 'object') return;
  if (Array.isArray(x)) { for (const y of x) each(y, f); return; }
  if (typeof x.type !== 'string') return;
  f(x);
  for (const k in x) {
    if (k[0] === '_' || !x.computed && (k === 'property' && x.type === 'MemberExpression' || k === 'key')) continue;
    each(x[k], f);
  }
};

const returnsIn = x => { let any = false; each(x, y => { if (y.type === 'ReturnStatement') any = true; }); return any; };
const alwaysReturns = x => !x ? false : x.type === 'ReturnStatement' ? true
  : x.type === 'BlockStatement' ? x.body.some(alwaysReturns)
  : x.type === 'IfStatement' && alwaysReturns(x.consequent) && alwaysReturns(x.alternate);
const listOf = x => !x ? [] : x.type === 'BlockStatement' ? x.body : [ x ];

// what comes after an if that returns goes into its other way
const ways = (list, i) => {
  const x = list[i], rest = list.slice(i + 1), yes = alwaysReturns(x.consequent), no = alwaysReturns(x.alternate);
  if (!yes && !no) return null;
  return [ yes ? listOf(x.consequent) : [ ...listOf(x.consequent), ...rest ], no ? listOf(x.alternate) : [ ...listOf(x.alternate), ...rest ] ];
};
// whether a body can be written without its returns, and whether it returns a value whatever way it goes
const shape = list => {
  for (let i = 0; i < list.length; i++) {
    const x = list[i];
    // (nor may there be anything that is never reached)
    if (x.type === 'ReturnStatement') return i < list.length - 1 ? null : x.argument ? 'value' : 'none';
    if (!returnsIn(x)) continue;
    if (x.type === 'BlockStatement') return shape([ ...x.body, ...list.slice(i + 1) ]);
    const two = x.type === 'IfStatement' ? ways(list, i)?.map(shape) : null;
    return !two || two.includes(null) ? null : two[0] === two[1] ? two[0] : 'none';
  }
  return 'none';
};

const STATEMENTS = new Set([ 'VariableDeclaration', 'VariableDeclarator', 'ExpressionStatement', 'BlockStatement', 'IfStatement', 'ReturnStatement', 'EmptyStatement' ]);
const PARTS = new Set([ 'Literal', 'Identifier', 'ThisExpression', 'MemberExpression', 'SequenceExpression', 'AssignmentExpression', 'UpdateExpression', 'CallExpression', 'ObjectPattern', 'Property', ...Object.keys(EXPRESSIONS) ]);

const isProgram = v => v?.scope?.type === 'Program';
const isMath = x => x.type === 'CallExpression' && x.callee.type === 'Identifier' && x.callee.name.startsWith('__Math_') && !x.callee._resolvedVariable;

// the class an initializer gives: itself, or in the call that holds the binding of its own name (`class _A`)
export const classOf = init => {
  if (init?.type === 'ClassExpression') return init;
  if (init?.type !== 'CallExpression' || init.arguments.length > 0 || !/^(Arrow)?Function/.test(init.callee.type)) return null;
  const body = init.callee.body;
  if (body.type !== 'BlockStatement') return classOf(body);
  for (const x of body.body) {
    if (x.type === 'ClassDeclaration') return x;
    const c = classOf(x.type === 'ReturnStatement' ? x.argument : x.type === 'VariableDeclaration' ? x.declarations[0].init : x.type === 'ExpressionStatement' ? (x.expression.right ?? x.expression) : null);
    if (c) return c;
  }
  return null;
};

// ---- which class something probably has: { body: a class's, of: what a list's elements have }
let methods = null, isBuiltinMethod = null;
const kinds = { own: new Map(), any: new Map(), names: new Map(), classes: new Map() };
const bare = name => name.replace(/#m.*$/, '').replace(/\$?\d+$/, '').toLowerCase();
const classNamed = x => {
  const node = x?.type === 'Identifier' ? x._resolvedVariable?.node : null;
  return (node?.type === 'ClassDeclaration' ? node : node?._declarator?.id === node ? classOf(node?._declarator.init) : null)?.body ?? null;
};
const isSame = (a, b) => a === b || !!a && !!b && a.body === b.body && a.list === b.list && (a.of === b.of || isSame(a.of, b.of));
const LISTS = { Array: TYPES.array, Uint8Array: TYPES.uint8array, Uint8ClampedArray: TYPES.uint8clampedarray, Int8Array: TYPES.int8array, Uint16Array: TYPES.uint16array, Int16Array: TYPES.int16array,
  Uint32Array: TYPES.uint32array, Int32Array: TYPES.int32array, Float32Array: TYPES.float32array, Float64Array: TYPES.float64array };
const builtinList = x => x?.type === 'Identifier' && !x._resolvedVariable && Object.hasOwn(LISTS, x.name) ? { list: LISTS[x.name] } : null;
// what a list's method gives back: the same kind of list, or an element
const SAME_LIST = new Set([ 'fill', 'slice', 'subarray', 'filter', 'sort', 'reverse', 'concat', 'splice', 'map' ]), ELEMENT = new Set([ 'pop', 'shift', 'at', 'find' ]);
const kindOf = (x, owner, deep = 0) => {
  if (!x || deep > 6) return null;
  switch (x.type) {
    case 'ThisExpression': return owner ? { body: owner } : null;
    case 'NewExpression': { const body = classNamed(x.callee); return body ? { body } : builtinList(x.callee); }
    case 'ArrayExpression': {
      const all = x.elements.map(y => kindOf(y, owner, deep + 1));
      return { list: TYPES.array, of: all[0] && all.every(y => isSame(y, all[0])) ? all[0] : null };
    }
    case 'Identifier': {
      const node = x._resolvedVariable?.node;
      const first = node?._takenDefault ?? (node?._declarator?.id === node ? node?._declarator.init : null);
      if (first) return kindOf(first, owner, deep + 1);
      if (!node) return null;
      // (sphere: a Sphere, center: what fields of that name have)
      if (!kinds.names.has(node)) return kinds.any.get(x.name) ?? kinds.any.get(x.name.replace(/#m.*$/, '').replace(/\$?\d+$/, '')) ?? kinds.classes.get(bare(x.name)) ?? null;
      return kinds.names.get(node);
    }
    case 'MemberExpression': {
      const of = kindOf(x.object, owner, deep + 1);
      if (x.computed) return of?.of ?? null;
      for (let body = of?.body; body; body = body._parentBody) {
        const kind = kinds.own.get(body)?.get(x.property.name);
        if (kind) return kind;
      }
      return kinds.any.get(x.property.name) ?? null;
    }
    // (what a method gives back is most often its receiver)
    case 'CallExpression': {
      if (x.callee.type !== 'MemberExpression' || x.callee.computed) return builtinList(x.callee);
      const of = builtinList(x.callee.object) ?? kindOf(x.callee.object, owner, deep + 1), { name } = x.callee.property;
      return of?.list == null ? of : name === 'map' || name === 'from' || name === 'of' ? { list: of.list } : SAME_LIST.has(name) ? of : ELEMENT.has(name) ? of.of ?? null : null;
    }
    case 'LogicalExpression': return kindOf(x.left, owner, deep + 1) ?? kindOf(x.right, owner, deep + 1);
    case 'ConditionalExpression': return kindOf(x.consequent, owner, deep + 1) ?? kindOf(x.alternate, owner, deep + 1);
  }
  return null;
};
export const kindOfList = (x, owner) => kindOf(x, owner)?.list ?? null;
// (before any of the program is generated, which lets go of it)
export const takenFrom = (program, byName, builtin) => {
  methods = byName;
  isBuiltinMethod = builtin;
  for (const k in kinds) kinds[k].clear();
  if (!program) return;

  // (lists of one kind with other elements: such a list)
  const both = (a, b) => isSame(a, b) ? a : a?.list != null && a.list === b?.list ? { list: a.list, of: a.of && b.of ? null : a.of ?? b.of } : null;
  const note = (map, name, kind) => { map.set(name, map.has(name) ? both(map.get(name), kind) : kind); };
  const stores = [], classes = [], calls = [];
  const walk = (x, owner, isMethod = false) => {
    if (!x || typeof x !== 'object') return;
    if (Array.isArray(x)) { for (const y of x) walk(y, owner); return; }
    if (typeof x.type !== 'string') return;
    if (x.type === 'ClassBody') {
      for (const y of x.body) {
        if (y.type === 'PropertyDefinition' && !y.computed && !y.static && y.key.type === 'Identifier') stores.push([ x, y.key.name, y.value ]);
        walk(y.value ?? y.body, x, y.type === 'MethodDefinition' && !y.static);
      }
      return;
    }
    if (x.superClass) classes.push(x);
    const named = x.type === 'ClassDeclaration' ? x : x.type === 'VariableDeclarator' && x.init ? classOf(x.init) : null;
    if (named && (x.id?.type === 'Identifier')) note(kinds.classes, bare(x.id.name), { body: named.body });
    if (x.type === 'CallExpression' || x.type === 'NewExpression') calls.push([ x, owner ]);
    if (x.type === 'ForOfStatement' && x.left.type === 'VariableDeclaration') calls.push([ x, owner ]);
    if (!isMethod && (x.type === 'FunctionExpression' || x.type === 'FunctionDeclaration')) owner = null;
    if (x.type === 'AssignmentPattern' && x.left.type === 'Identifier') x.left._takenDefault = x.right;
    if (x.type === 'AssignmentExpression' && x.operator === '=') calls.push([ x, owner ]);
    // (three.js: Object.defineProperties(this, { position: { value: position } }))
    if (owner && x.type === 'CallExpression' && x.arguments[0]?.type === 'ThisExpression' && x.arguments[1]?.type === 'ObjectExpression') for (const y of x.arguments[1].properties) {
      const value = y.key?.type === 'Identifier' && y.value.type === 'ObjectExpression' ? y.value.properties.find(z => z.key?.name === 'value') : null;
      if (value) stores.push([ owner, y.key.name, value.value ]);
    }
    for (const k in x) if (k[0] !== '_') walk(x[k], owner);
  };
  walk(program, null);
  for (const x of classes) x.body._parentBody = classNamed(x.superClass);

  const field = (owner, name, kind) => {
    if (!kind) return;
    if (owner) { if (!kinds.own.has(owner)) kinds.own.set(owner, new Map()); note(kinds.own.get(owner), name, kind); }
    note(kinds.any, name, kind);
  };
  const variable = (node, kind) => { if (node && kind) note(kinds.names, node, kind); };
  const into = (to, owner, kind) => {
    if (to.type === 'Identifier') variable(to._resolvedVariable?.node, kind);
    if (to.type === 'MemberExpression' && !to.computed && to.property.type === 'Identifier') field(to.object.type === 'ThisExpression' ? owner : null, to.property.name, kind);
    // (list[i] = v, below list.push(v))
    if (to.type === 'MemberExpression' && to.computed && kind) into(to.object, owner, { of: kind });
  };
  const functionOf = (x, owner) => {
    if (x.type === 'NewExpression') return classNamed(x.callee)?.body.find(y => y.kind === 'constructor')?.value;
    if (x.callee.type === 'MemberExpression') return x.callee.computed || x.callee.property.type !== 'Identifier' ? null : methodOf(x, owner)?.ast;
    const node = x.callee.type === 'Identifier' ? x.callee._resolvedVariable?.node : null, made = node?._declarator?.id === node ? node?._declarator.init : node;
    return /^(Arrow)?Function/.test(made?.type) ? made : null;
  };
  // (one's may be known from another's)
  for (let k = 0; k < 3; k++) {
    for (const [ owner, name, value ] of stores) field(owner, name, kindOf(value, owner));
    for (const [ x, owner ] of calls) {
      if (x.type === 'AssignmentExpression') { into(x.left, owner, kindOf(x.right, owner)); continue; }
      if (x.type === 'ForOfStatement') { variable(x.left.declarations[0].id, kindOf(x.right, owner)?.of); continue; }
      const all = x.arguments.map(y => kindOf(y, owner));
      if (x.callee.type === 'MemberExpression' && x.callee.property.name === 'push' && all[0]) into(x.callee.object, owner, { of: all[0] });
      const fn = all.some(y => y) ? functionOf(x, owner) : null;
      if (fn) fn.params.forEach((p, i) => { const to = p.type === 'AssignmentPattern' ? p.left : p; if (to.type === 'Identifier') variable(to, all[i]); });
    }
  }
};
const methodOf = ({ callee: { object, property }, arguments: args }, owner) => {
  const all = (methods[property.name] ?? []).filter(m => m.ast._ownerClass?.type === 'ClassBody' && !m.ast._ownerStatic);
  if (all.length === 0) return null;
  const kind = kindOf(object, owner), of = body => all.find(m => m.ast._ownerClass === body) ?? null;
  if (kind) return kind.body ? of(kind.body) : null;
  if (all.length === 1 && !isBuiltinMethod(property.name)) return all[0];
  // a.add(b), a.copy(b): of the same class most often
  const like = kindOf(args[0], owner);
  return like?.body ? of(like.body) : null;
};

// ---- what can be taken in
// { params, body, returns, path, pure, names } of a function, else null. path: it gives back this or a parameter
const about = fn => {
  if (fn._takeable !== undefined) return fn._takeable;
  fn._takeable = null; // (one that calls itself)
  if (fn.async || fn.generator) return null;
  const params = fn.params.map(p => p.type === 'AssignmentPattern' ? p.left : p), owner = fn._ownerClass ?? null;
  if (params.some(p => p.type !== 'Identifier')) return null;
  const body = fn.body.type === 'BlockStatement' ? fn.body.body : [ { type: 'ReturnStatement', argument: fn.body } ];

  const own = new Set(params), names = new Map(), info = new Map(params.map((p, i) => [ p, { id: p, fallback: fn.params[i].right ?? null, written: false, place: false, index: false } ]));
  let nodes = 0, depth = 1, ok = true, pure = true;
  const refs = [];
  each(body, x => {
    nodes++;
    if (!STATEMENTS.has(x.type) && !PARTS.has(x.type) || x.optional || x.type === 'ThisExpression' && !owner) ok = false;
    if (x.type === 'VariableDeclaration') {
      if (x.kind !== 'let' && x.kind !== 'const') ok = false;
      for (const { id } of x.declarations) {
        for (const y of id.type === 'ObjectPattern' ? id.properties.map(p => p.value) : [ id ]) if (y?.type === 'Identifier') own.add(y); else ok = false;
      }
    }
    if (x.type === 'Identifier') refs.push(x);
  });
  if (!ok || nodes > MOST_NODES) return null;
  for (const x of refs) {
    const v = x._resolvedVariable;
    if (own.has(x) || own.has(v?.node)) continue;
    // (Infinity, __Math_sqrt)
    if (v && !isProgram(v) || !v && x.name === 'arguments') return null;
    names.set(x.name, v ?? null);
  }

  const paramOf = x => x?.type === 'Identifier' ? info.get(x._resolvedVariable?.node) : undefined;
  const outside = x => x.type === 'MemberExpression' || !own.has(x._resolvedVariable?.node);
  each(body, x => {
    if (x.type === 'MemberExpression') {
      const p = paramOf(x.object);
      if (p) p.place = true;
      if (x.computed) each(x.property, y => { const q = paramOf(y); if (q) q.index = true; });
    }
    if (x.type === 'VariableDeclarator' && x.id.type === 'ObjectPattern' && paramOf(x.init)) paramOf(x.init).place = true;
    if (x.type === 'AssignmentExpression' || x.type === 'UpdateExpression') {
      const to = x.left ?? x.argument, p = paramOf(to);
      if (p) p.written = true;
      if (outside(to)) pure = false;
    }
    if (x.type === 'CallExpression' && !isMath(x)) {
      const f = called(x, owner);
      if (!f) { ok = false; return; }
      depth = Math.max(depth, f.depth + 1);
      nodes += f.nodes;
      pure &&= f.pure;
      for (const [ k, v ] of f.names) names.set(k, v);
      f.params.forEach((q, i) => { const p = paramOf(x.arguments[i]); if (p) { p.place ||= q.place; p.index ||= q.index; } });
    }
  });
  const returns = shape(body), last = body.at(-1);
  if (!ok || depth > DEEPEST || nodes > MOST_NODES || returns === null) return null;
  const path = last?.type === 'ReturnStatement' && !body.slice(0, -1).some(returnsIn) && (last.argument?.type === 'ThisExpression' || !!paramOf(last.argument)?.place && !paramOf(last.argument).written ||
    last.argument?.type === 'CallExpression' && !isMath(last.argument) && called(last.argument, owner).path);
  return fn._takeable = { params: [ ...info.values() ], body, returns, path, pure, names, nodes, depth, owner, func: null };
};

const called = (x, owner) => {
  const { callee } = x;
  if (x.type !== 'CallExpression' || x.optional || x.arguments.some(a => a.type === 'SpreadElement')) return null;
  let f = null;
  if (callee.type === 'MemberExpression') {
    if (callee.computed || callee.optional || callee.property.type !== 'Identifier' || !methods[callee.property.name]) return null;
    if (!isPath(callee.object) && !(callee.object.type === 'CallExpression' && called(callee.object, owner)?.path)) return null;
    const func = methodOf(x, owner);
    f = func && about(func.ast);
    if (f) f.func = func;
  } else if (callee.type === 'Identifier' && isProgram(callee._resolvedVariable) && !callee._tdz && !callee._tdzCheck && !callee._withs) {
    // (var f = x => ..: undefined or that one, which the run asks)
    const v = callee._resolvedVariable, { node } = v, init = node._declarator?.id === node && (v.kind === 'const' || v.kind === 'var' && !v.again) ? node._declarator.init : null;
    const fn = node.type === 'FunctionDeclaration' ? node : init?.type === 'ArrowFunctionExpression' || init?.type === 'FunctionExpression' && !init.id ? init : null;
    f = !fn || node._writes || fn._reassigned ? null : about(fn);
  }
  return f && x.arguments.length <= f.params.length && f.params.every((p, i) => i < x.arguments.length || p.fallback?.type === 'Literal') ? f : null;
};

// ---- the statements without them
let count = 0;
const nameFor = ({ name }) => ({ type: 'Identifier', name: `#t${count++}_${name.replace(/^#t\d+_/, '')}`, _taken: true });
const declare = (kind, id, init) => ({ type: 'VariableDeclaration', kind, declarations: [ { type: 'VariableDeclarator', id, init } ] });
const isSettled = x => x.type === 'Literal' || x.type === 'Identifier' && (x._taken || x._resolvedVariable != null && !x._tdz && !x._tdzCheck && !x._withs);
const isPath = x => x.type === 'ThisExpression' || x.type === 'Identifier' ? true : x.type === 'MemberExpression' && !x.optional && isPath(x.object) && (!x.computed || isIndex(x.property));
const isIndex = x => x.type === 'Literal' || x.type === 'Identifier' || x.type === 'BinaryExpression' && isIndex(x.left) && isIndex(x.right);

// at: { map: what stands for a function's own names (null in the statement itself), self: for its this, owner: the class
// whose method it is }; out: the statements so far
const inline = (x, f, at, out, free, value) => {
  let self = null;
  if (f.func) {
    self = expression(x.callee.object, at, out, free);
    out.push({ type: 'TakenMethod', object: self, name: x.callee.property.name, _func: f.func });
  } else if (x.callee._resolvedVariable.node.type !== 'FunctionDeclaration') out.push({ type: 'TakenHeld', callee: x.callee });
  const args = argumentsOf(x, at, out, free, f), map = new Map();
  f.params.forEach(({ id, fallback, written, place, index }, i) => {
    // (one that may be undefined where there is a default is asked to be a number)
    const a = args[i] ?? fallback;
    if (!written && (isSettled(a) && (!fallback || a.type === 'Literal') || place && isPath(a) || index && !place && isIndex(a))) { map.set(id, a); return; }
    const own = nameFor(id);
    out.push(declare(written ? 'let' : 'const', own, a));
    map.set(id, own);
  });
  return within(f.body, { map, self, owner: f.owner }, out, value ? 'value' : null);
};
// (a receiver, and what is before an argument that stores, may be a path: a run stores no objects)
const argumentsOf = (x, at, out, free, f = null) => x.arguments.map((y, i) => expression(y, at, out, free && x.arguments.slice(0, i).every((z, j) => z.type === 'Literal' || !!f?.params[j].place && isPath(z))));

// to: null where what is returned is not needed, 'value' where it is given back, else the variable it goes into
const within = (list, at, out, to) => {
  for (let i = 0; i < list.length; i++) {
    const x = list[i];
    if (x.type === 'ReturnStatement') {
      if (!x.argument) return null;
      if (to === null && x.argument.type === 'CallExpression' && !isMath(x.argument)) { effect(x.argument, at, out); return null; }
      const value = expression(x.argument, at, out, true);
      if (to === 'value') return value;
      if (to !== null) out.push({ type: 'ExpressionStatement', expression: { type: 'AssignmentExpression', operator: '=', left: to, right: value } });
        // (a parameter's path is one that the body takes from)
        else if (!isSettled(value) && x.argument.type !== 'Identifier' && x.argument.type !== 'ThisExpression') out.push(declare('const', nameFor({ name: 'unused' }), value));
      return null;
    }
    if (!returnsIn(x)) { statement(x, at, out); continue; }
    if (x.type === 'BlockStatement') return within([ ...x.body, ...list.slice(i + 1) ], at, out, to);
    const [ yes, no ] = ways(list, i), test = expression(x.test, at, out, true), into = to === 'value' ? nameFor({ name: 'result' }) : to, a = [], b = [];
    if (to === 'value') out.push(declare('let', into, null));
    within(yes, at, a, into);
    within(no, at, b, into);
    out.push({ type: 'IfStatement', test, consequent: { type: 'BlockStatement', body: a }, alternate: b.length > 0 ? { type: 'BlockStatement', body: b } : null });
    return to === 'value' ? into : null;
  }
  return null;
};

// free: nothing of its statement is read before it, so that a call in its place may store
const expression = (x, at, out, free) => {
  if (!x) return x;
  if (x.type === 'Identifier') return at.map?.get(x._resolvedVariable?.node) ?? x;
  if (x.type === 'ThisExpression') return at.self ?? x;
  if (x.type === 'CallExpression') {
    const f = isMath(x) ? null : called(x, at.owner);
    if (f && f.returns === 'value' && (free || f.pure) && fits(f)) return inline(x, f, at, out, free, true);
    return { ...x, arguments: argumentsOf(x, at, out, free && isMath(x)) };
  }
  if (x.type === 'MemberExpression') return { ...x, object: expression(x.object, at, out, free), property: x.computed ? expression(x.property, at, out, false) : x.property };
  const parts = EXPRESSIONS[x.type];
  if (!parts) return x;
  const y = { ...x };
  parts.forEach((k, i) => { y[k] = expression(x[k], at, out, free && (i === 0 || x.type === 'BinaryExpression' && x.left.type === 'Literal')); });
  return y;
};

const effect = (e, at, out) => {
  const some = (test, yes, no) => {
    const a = [], b = [];
    effect(yes, at, a);
    if (no) effect(no, at, b);
    out.push({ type: 'IfStatement', test, consequent: { type: 'BlockStatement', body: a }, alternate: no ? { type: 'BlockStatement', body: b } : null });
  };
  switch (e.type) {
    case 'SequenceExpression': for (const x of e.expressions) effect(x, at, out); return;
    case 'LogicalExpression': if (e.operator === '??') break; {
      const test = expression(e.left, at, out, true);
      return some(e.operator === '&&' ? test : { type: 'UnaryExpression', operator: '!', prefix: true, argument: test }, e.right);
    }
    case 'ConditionalExpression': return some(expression(e.test, at, out, true), e.consequent, e.alternate);
    case 'AssignmentExpression': {
      const left = expression(e.left, at, out, false);
      out.push({ type: 'ExpressionStatement', expression: { ...e, left, right: expression(e.right, at, out, e.operator === '=') } });
      return;
    }
    case 'UpdateExpression': out.push({ type: 'ExpressionStatement', expression: { ...e, argument: expression(e.argument, at, out, false) } }); return;
    case 'CallExpression': {
      const f = isMath(e) ? null : called(e, at.owner);
      if (!f || !fits(f)) break;
      inline(e, f, at, out, true, false);
      return;
    }
  }
  out.push({ type: 'ExpressionStatement', expression: expression(e, at, out, false) });
};

const block = (x, at) => {
  if (!x) return x;
  const body = [];
  for (const y of listOf(x)) statement(y, at, body);
  return { type: 'BlockStatement', body };
};

const statement = (x, at, out) => {
  if (x.type === 'EmptyStatement') return;
  if (at.map === null && !hasCall(x, at.owner)) { out.push(x); return; }
  switch (x.type) {
    case 'VariableDeclaration': for (const d of x.declarations) {
      const init = expression(d.init, at, out, true);
      let { id } = d;
      if (at.map !== null) {
        const own = y => { const to = nameFor(y); at.map.set(y, to); return to; };
        id = id.type === 'ObjectPattern' ? { ...id, properties: id.properties.map(p => ({ ...p, value: own(p.value) })) } : own(id);
      }
      out.push({ ...x, declarations: [ { ...d, id, init } ] });
    } return;
    case 'ExpressionStatement': effect(x.expression, at, out); return;
    case 'BlockStatement': out.push(block(x, at)); return;
    case 'IfStatement': {
      const test = expression(x.test, at, out, true);
      out.push({ ...x, test, consequent: block(x.consequent, at), alternate: block(x.alternate, at) });
      return;
    }
    case 'ReturnStatement': out.push({ ...x, argument: expression(x.argument, at, out, true) }); return;
  }
  out.push(x);
};

let fits = null;
const hasCall = (x, owner) => { let any = false; each(x, y => { if (!any && y.type === 'CallExpression' && !isMath(y)) { const f = called(y, owner); if (f && fits(f)) any = true; } }); return any; };

// the names a function has of its own or from one around it: a callee's names of the program must not be among them
const namesIn = scope => scope.ast._ownNames ??= (() => {
  const names = new Set();
  each([ scope.ast.params, scope.ast.body ], x => { if (x.type === 'Identifier' && !isProgram(x._resolvedVariable)) names.add(x.name); });
  return names;
})();

// (not kept on the statement, whose copies would have it too)
let done = new WeakMap();
// owner: the class whose method the statement is in
export default (scope, x, owner) => {
  if (done.has(x)) return done.get(x);
  const own = scope.ast ? namesIn(scope) : null;
  // (a name with no variable, Infinity or __Math_sqrt, is in both)
  fits = own === null ? () => false : f => { for (const [ name, v ] of f.names) if (v !== null && own.has(name)) return false; return true; };
  const out = [];
  statement(x, { map: null, self: null, owner }, out);
  done.set(x, out);
  return out;
};
