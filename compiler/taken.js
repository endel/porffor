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

// ---- variables of a module that are given a value once (var too: undefined until then), and what that surely is
const once = new Map();
const isOnce = v => once.has(v?.node) && !v.again && !v.node._writes;
export const givenOnce = x => x._resolvedVariable?.kind === 'const' || isOnce(x._resolvedVariable);
// whether new gives a plain object: no parent that makes something else, no constructor that returns
const givesObject = c => {
  if (!c || c.decorators?.length > 0 || returnsIn(c.body.body.find(x => x.kind === 'constructor')?.value.body.body)) return false;
  if (!c.superClass) return true;
  const v = c.superClass.type === 'Identifier' ? c.superClass._resolvedVariable : null, node = v?.node;
  if (!node || node === c || node._writes || v.again) return false;
  const init = node._declarator?.id === node && (v.kind === 'const' || isOnce(v)) ? node._declarator.init : null;
  return givesObject(node.type === 'ClassDeclaration' ? node : init?.type === 'ClassExpression' ? init : null);
};
const madeBy = (x, deep = 0) => {
  if (!x || deep > 4) return null;
  if (x.type === 'ArrayExpression') return TYPES.array;
  if (x.type === 'ObjectExpression') return TYPES.object;
  const v = x.type === 'Identifier' ? x._resolvedVariable : x.callee?.type === 'Identifier' && !x.optional ? x.callee._resolvedVariable : null, node = v?.node;
  if (!node || node._writes || v.again) return null;
  const init = node._declarator?.id === node && (v.kind === 'const' || isOnce(v)) ? node._declarator.init : null;
  if (x.type === 'Identifier') return madeBy(init, deep + 1);
  if (x.type === 'NewExpression') return givesObject(node.type === 'ClassDeclaration' ? node : init?.type === 'ClassExpression' ? init : null) ? TYPES.object : null;
  if (x.type !== 'CallExpression') return null;
  const fn = node.type === 'FunctionDeclaration' && !node._reassigned ? node : init?.type === 'ArrowFunctionExpression' || init?.type === 'FunctionExpression' ? init : null;
  if (!fn || fn.async || fn.generator) return null;
  if (fn.body.type !== 'BlockStatement') return madeBy(fn.body, deep + 1);
  if (fn.body.body.at(-1)?.type !== 'ReturnStatement') return null;
  const kinds = new Set();
  each(fn.body.body, y => { if (y.type === 'ReturnStatement') kinds.add(madeBy(y.argument, deep + 1)); });
  return kinds.size === 1 ? [ ...kinds ][0] : null;
};
export const surely = x => x?.type === 'Identifier' && isOnce(x._resolvedVariable) ? x._resolvedVariable.node._surely ??= madeBy(x) ?? 0 : 0;

// ---- where fields probably are: the layouts that literals and constructors of the program give their objects
const layouts = { all: new Set(), by: new Map(), of: new Map() };
const plainKey = p => p.computed ? null : p.key.type === 'Identifier' ? p.key.name : typeof p.key.value === 'string' && !/^\d+$/.test(p.key.value) ? p.key.value : null;
const literalLayout = x => {
  const names = new Map();
  for (const p of x.properties) {
    const name = p.type === 'Property' ? plainKey(p) : null;
    if (name === null || name === '__proto__') break;
    if (!names.has(name)) names.set(name, names.size);
  }
  return names;
};
// a class's: its parent's, its fields, what its constructor gives this, up to a field that only some get
const classLayout = body => {
  if (layouts.of.has(body)) return layouts.of.get(body);
  const names = new Map(), add = name => { if (!names.has(name)) names.set(name, names.size); };
  layouts.of.set(body, names);
  if (body._parentBody) for (const name of classLayout(body._parentBody).keys()) add(name);
  for (const x of body.body) if (x.type === 'PropertyDefinition' && !x.static && x.key.type !== 'PrivateIdentifier') { const name = plainKey(x); if (name === null) return names; add(name); }
  fieldsGiven(body.body.find(x => x.kind === 'constructor')?.value.body.body ?? [], names, add);
  return names;
};
const givesThis = x => x.type === 'AssignmentExpression' && x.left.type === 'MemberExpression' && x.left.object.type === 'ThisExpression' ? x.left : null;
const fieldsGiven = (list, names, add) => {
  for (const x of list) {
    let e = x.type === 'ExpressionStatement' ? x.expression : null;
    const chain = [];
    for (; e && givesThis(e); e = e.right) chain.push(e.left);
    for (const to of chain.reverse()) { if (to.computed) return; if (to.property.type === 'Identifier') add(to.property.name); }
    if (e?.type === 'CallExpression' && e.arguments[0]?.type === 'ThisExpression' && e.callee.type === 'MemberExpression') {
      const [ , a ] = e.arguments, name = e.callee.property.name;
      if (name === 'defineProperty' && typeof a?.value === 'string') add(a.value);
      else if (name === 'defineProperties' && a?.type === 'ObjectExpression') for (const p of a.properties) { const key = p.type === 'Property' ? plainKey(p) : null; if (key === null) return; add(key); }
    }
    let some = false;
    if (chain.length === 0) each(x, y => { const to = givesThis(y); if (to && (to.computed || !names.has(to.property.name))) some = true; });
    if (some) return;
  }
};
// what is asked of a variable, a field or a list's elements: names, and where its value goes on to
const asked = { ids: new Map(), names: new Map(), to: new Map(), all: new Map() };
const keyOf = x => {
  if (x?.type === 'Identifier') {
    if (x._from) return keyOf(x._from);
    const node = (x._of ?? x)._resolvedVariable?.node ?? x;
    if (!asked.ids.has(node)) asked.ids.set(node, 'v' + asked.ids.size);
    return asked.ids.get(node);
  }
  if (x?.type !== 'MemberExpression') return null;
  if (!x.computed) return x.property.type === 'Identifier' ? '.' + x.property.name : null;
  const of = keyOf(x.object);
  return of && of + '[]';
};
const add = (map, key, x) => { if (key && x) if (map.has(key)) map.get(key).add(x); else map.set(key, new Set([ x ])); };
const flows = (from, to) => {
  if (!from || !to) return;
  if (to.type === 'AssignmentPattern') to = to.left;
  const key = keyOf(from);
  if (to.type === 'ObjectPattern') for (const p of to.properties) { const name = p.type === 'Property' ? plainKey(p) : null; if (name) { add(asked.names, key, name); add(asked.to, '.' + name, keyOf(p.value.type === 'AssignmentPattern' ? p.value.left : p.value)); } }
    else add(asked.to, key, keyOf(to));
};
const askedOf = key => {
  if (!key) return new Set();
  if (asked.all.has(key)) return asked.all.get(key);
  const seen = new Set([ key ]), out = new Set();
  for (const k of seen) {
    for (const name of asked.names.get(k) ?? []) out.add(name);
    if (seen.size < 64) for (const to of asked.to.get(k) ?? []) seen.add(to);
    // (what a list is given to has its elements)
    if (k.endsWith('[]') && seen.size < 64) for (const to of asked.to.get(k.slice(0, -2)) ?? []) seen.add(to + '[]');
  }
  asked.all.set(key, out);
  return out;
};
// name → slot of the fields asked of x, where the layouts that have them all agree, or those that have most of what else
// is asked of it; null: not known
export const slotsFor = (x, owner, names) => {
  const pick = l => new Map(names.map(name => [ name, l.get(name) ])), agree = all => all.every(l => names.every(name => l.get(name) === all[0].get(name)));
  const body = x && kindOf(x, owner)?.body, own = body?.type === 'ClassBody' ? classLayout(body) : body?.type === 'ObjectExpression' ? literalLayout(body) : null;
  if (own && names.every(name => own.has(name))) return fine(pick(own));
  let few = null;
  for (const name of names) { const l = layouts.by.get(name) ?? []; if (!few || l.length < few.length) few = l; }
  let all = (few ?? []).filter(l => names.every(name => l.has(name)));
  if (all.length === 0) return null;
  if (!agree(all)) {
    const more = [ ...askedOf(keyOf(x)) ], has = all.map(l => more.reduce((n, name) => n + l.has(name), 0)), most = Math.max(...has);
    all = all.filter((l, i) => has[i] === most);
    if (!agree(all)) return null;
  }
  return fine(pick(all[0]));
};
const fine = slots => [ ...slots.values() ].some(i => i > 250) ? null : slots;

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
const builtinList = (x, deep = 0) => {
  if (x?.type === 'ConditionalExpression') return builtinList(x.consequent, deep + 1) ?? builtinList(x.alternate, deep + 1);
  if (x?.type !== 'Identifier') return null;
  if (!x._resolvedVariable) return Object.hasOwn(LISTS, x.name) ? { list: LISTS[x.name] } : null;
  const { node } = x._resolvedVariable;
  return deep < 3 && node?._declarator?.id === node ? builtinList(node._declarator.init, deep + 1) : null;
};
// what a function gives back, by its return statements
const givenBack = fn => {
  if (!fn._gives) {
    fn._gives = [];
    if (fn.body.type !== 'BlockStatement') fn._gives.push(fn.body);
    else each(fn.body.body, y => { if (y.type === 'ReturnStatement' && y.argument && fn._gives.length < 4) fn._gives.push(y.argument); });
  }
  return fn._gives;
};
const kindGiven = (x, deep) => {
  const node = x.callee._resolvedVariable?.node, made = node?._declarator?.id === node ? node?._declarator.init : node;
  if (!/^(Arrow)?Function/.test(made?.type) || made.async || made.generator) return null;
  for (const y of givenBack(made)) { const kind = kindOf(y, null, deep + 1); if (kind) return kind; }
  return null;
};
// what a list's method gives back: the same kind of list, or an element
const SAME_LIST = new Set([ 'fill', 'slice', 'subarray', 'filter', 'sort', 'reverse', 'concat', 'splice', 'map' ]), ELEMENT = new Set([ 'pop', 'shift', 'at', 'find' ]);
const kindOf = (x, owner, deep = 0) => {
  if (!x || deep > 6) return null;
  switch (x.type) {
    case 'ThisExpression': return owner ? { body: owner } : null;
    case 'NewExpression': { const body = classNamed(x.callee); return body ? { body } : builtinList(x.callee); }
    case 'ObjectExpression': return { literal: true };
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
      if (x.callee.type !== 'MemberExpression' || x.callee.computed) return builtinList(x.callee) ?? (x.callee.type === 'Identifier' ? kindGiven(x, deep) : null);
      const of = builtinList(x.callee.object) ?? kindOf(x.callee.object, owner, deep + 1), { name } = x.callee.property;
      return of?.list == null ? of : name === 'map' || name === 'from' || name === 'of' ? { list: of.list } : SAME_LIST.has(name) ? of : ELEMENT.has(name) ? of.of ?? null : null;
    }
    case 'LogicalExpression': return kindOf(x.left, owner, deep + 1) ?? kindOf(x.right, owner, deep + 1);
    case 'ConditionalExpression': return kindOf(x.consequent, owner, deep + 1) ?? kindOf(x.alternate, owner, deep + 1);
  }
  return null;
};
// (0: an object, whose keys are most likely names)
export const kindOfList = (x, owner) => { const kind = kindOf(x, owner); return kind?.list ?? (kind?.literal ? 0 : null); };
// (before any of the program is generated, which lets go of it)
export const takenFrom = (program, byName, builtin) => {
  methods = byName;
  isBuiltinMethod = builtin;
  for (const k in kinds) kinds[k].clear();
  for (const k in layouts) layouts[k].clear();
  for (const k in asked) asked[k].clear();
  once.clear();
  if (!program) return;
  if (Prefs.module) for (const x of program.body) {
    const y = x.type === 'ExportNamedDeclaration' ? x.declaration : x;
    if (y?.type === 'VariableDeclaration') for (const { id, init } of y.declarations) if (init && id.type === 'Identifier') once.set(id, init);
  }

  // (lists of one kind with other elements: such a list)
  const both = (a, b) => isSame(a, b) ? a : a?.list != null && a.list === b?.list ? { list: a.list, of: a.of && b.of ? null : a.of ?? b.of } : null;
  const note = (map, name, kind) => { map.set(name, map.has(name) ? both(map.get(name), kind) : kind); };
  const stores = [], classes = [], calls = [], bodies = [], passed = [];
  const walk = (x, owner, isMethod = false) => {
    if (!x || typeof x !== 'object') return;
    if (Array.isArray(x)) { for (const y of x) walk(y, owner); return; }
    if (typeof x.type !== 'string') return;
    if (x.type === 'ObjectExpression') {
      layouts.all.add(literalLayout(x));
      for (const p of x.properties) if (p.type === 'Property' && !p.computed && p.key.type === 'Identifier') { stores.push([ null, p.key.name, p.value ]); const key = keyOf(p.value); if (key) add(asked.to, key, '.' + p.key.name); }
    }
    if (x.type === 'MemberExpression' && !x.computed && x.property.type === 'Identifier' && x.property.name !== 'length') add(asked.names, keyOf(x.object), x.property.name);
    if (x.type === 'VariableDeclarator') flows(x.init, x.id);
    if (x.type === 'AssignmentExpression' && x.operator === '=') flows(x.right, x.left);
    if (x.type === 'ForOfStatement') add(asked.to, (key => key && key + '[]')(keyOf(x.right)), keyOf(x.left.type === 'VariableDeclaration' ? x.left.declarations[0].id : x.left));
    if (x.type === 'CallExpression' && x.callee.type === 'Identifier') passed.push(x);
    if (x.type === 'ClassBody') {
      bodies.push(x);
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
    if (!isMethod && (x.type === 'FunctionExpression' || x.type === 'FunctionDeclaration')) {
      owner = null;
      const names = new Map();
      fieldsGiven(x.body.body, names, name => { if (!names.has(name)) names.set(name, names.size); });
      layouts.all.add(names);
    }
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
  for (const body of bodies) layouts.all.add(classLayout(body));
  for (const names of layouts.all) for (const name of names.keys()) if (layouts.by.has(name)) layouts.by.get(name).push(names); else layouts.by.set(name, [ names ]);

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
  for (const x of passed) functionOf(x, null)?.params.forEach((p, i) => { if (x.arguments[i]?.type !== 'SpreadElement') flows(x.arguments[i], p); });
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

// ---- what is read and stored
// { reads, writes: of variables (what declares them, or a name), '.name' of any object, '[]' of any list; any: something
// is called that may do either to all but the function's own variables; shared: some of it is not one of those }
const NOTHING = { reads: new Set(), writes: new Set(), any: false, shared: false };
const both = (...list) => {
  const some = list.filter(t => t !== NOTHING);
  if (some.length < 2) return some[0] ?? NOTHING;
  return { reads: new Set(some.flatMap(t => [ ...t.reads ])), writes: new Set(some.flatMap(t => [ ...t.writes ])), any: some.some(t => t.any), shared: some.some(t => t.shared) };
};
const hits = (a, b) => { for (const k of a) if (b.has(k)) return true; return false; };
// whether it matters which of the two comes first
export const conflict = (a, b) => a.any && (b.any || b.shared) || b.any && a.shared || hits(a.writes, b.reads) || hits(a.writes, b.writes) || hits(b.writes, a.reads);
const FIXED = new Set([ 'undefined', 'NaN', 'Infinity' ]);
// own: names that are not counted. without: a ++ or -- of which only the way to what it steps is
export const touches = (list, owner, own = null, without = null) => {
  const t = { reads: new Set(), writes: new Set(), any: false, shared: false };
  const variable = (x, to) => {
    const v = x._taken ? null : x._resolvedVariable;
    if (own?.has(x) || own?.has(v?.node) || !x._taken && !v && (FIXED.has(x.name) || x.name.startsWith('__Math_'))) return;
    if (!x._taken && (!v || isProgram(v) || v.func?._capturedVars?.[x.name] || x._withs)) t.shared = true;
    to.add(x._taken ? x.name : v?.node ?? x.name);
  };
  const store = (x, also) => {
    if (x.type === 'Identifier') { if (also) variable(x, t.reads); variable(x, t.writes); return; }
    if (x.type !== 'MemberExpression') {
      if (x.type === 'ObjectPattern' || x.type === 'ArrayPattern') t.any = true;
      go(x);
      return;
    }
    way(x);
    const k = x.computed ? '[]' : '.' + x.property.name;
    if (also) t.reads.add(k);
    t.writes.add(k);
    t.shared = true;
  };
  const way = x => { go(x.object); if (x.computed) go(x.property); };
  const go = x => {
    if (!x || typeof x !== 'object') return;
    if (Array.isArray(x)) { for (const y of x) go(y); return; }
    switch (x.type) {
      case 'Identifier': variable(x, t.reads); return;
      case 'MemberExpression': way(x); t.reads.add(x.computed ? '[]' : '.' + x.property.name); t.shared = true; return;
      case 'UpdateExpression': if (x !== without) store(x.argument, true); else if (x.argument.type === 'MemberExpression') way(x.argument); return;
      case 'AssignmentExpression': store(x.left, x.operator !== '='); go(x.right); return;
      case 'CallExpression': {
        if (!isMath(x)) {
          const f = called(x, owner), of = f ? f.touch : null;
          if (!of) t.any = true; else { for (const k of of.reads) t.reads.add(k); for (const k of of.writes) t.writes.add(k); t.any ||= of.any; t.shared ||= of.shared; }
          if (x.callee.type === 'MemberExpression') way(x.callee); else go(x.callee);
        }
        go(x.arguments);
        return;
      }
      case 'ObjectPattern': for (const y of x.properties) { if (y.type !== 'Property' || y.computed) t.any = true; else t.reads.add('.' + (y.key.name ?? y.key.value)); go(y.value ?? y.argument); } t.shared = true; return;
      case 'UnaryExpression': if (x.operator === 'delete') t.any = true; break;
      case 'NewExpression': case 'TaggedTemplateExpression': case 'YieldExpression': case 'AwaitExpression': case 'ImportExpression': t.any = true; break;
      case 'FunctionExpression': case 'ArrowFunctionExpression': case 'ClassExpression': each(x, y => { if (y.type === 'Identifier') variable(y, t.reads); }); t.shared = true; return;
    }
    for (const k in x) if (k[0] !== '_' && (x.computed || k !== 'key')) go(x[k]);
  };
  go(list);
  return t;
};
// what comes before the value in x = value, a[i] += value
export const touchesOfTarget = (x, operator, owner) => {
  const way = x.type === 'MemberExpression' ? touches(x.computed ? [ x.object, x.property ] : x.object, owner) : x.type === 'Identifier' ? NOTHING : touches(x, owner);
  return operator === '=' ? way : both(way, touches(x, owner));
};

// ---- what can be taken in
// { params, body, returns, path, touch, names } of a function, else null. path: it gives back this or a parameter
const about = fn => {
  if (fn._takeable !== undefined) return fn._takeable;
  fn._takeable = null; // (one that calls itself)
  if (fn.async || fn.generator) return null;
  const params = fn.params.map(p => p.type === 'AssignmentPattern' ? p.left : p), owner = fn._ownerClass ?? null;
  if (params.some(p => p.type !== 'Identifier')) return null;
  const body = fn.body.type === 'BlockStatement' ? fn.body.body : [ { type: 'ReturnStatement', argument: fn.body } ];

  const own = new Set(params), names = new Map(), info = new Map(params.map((p, i) => [ p, { id: p, fallback: fn.params[i].right ?? null, written: false, place: false, index: false } ]));
  let nodes = 0, depth = 1, ok = true;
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
    }
    if (x.type === 'CallExpression' && !isMath(x)) {
      const f = called(x, owner);
      if (!f) { ok = false; return; }
      depth = Math.max(depth, f.depth + 1);
      nodes += f.nodes;
      for (const [ k, v ] of f.names) names.set(k, v);
      f.params.forEach((q, i) => { const p = paramOf(x.arguments[i]); if (p) { p.place ||= q.place; p.index ||= q.index; } });
    }
  });
  const returns = shape(body), last = body.at(-1);
  if (!ok || depth > DEEPEST || nodes > MOST_NODES || returns === null) return null;
  const path = last?.type === 'ReturnStatement' && !body.slice(0, -1).some(returnsIn) && (last.argument?.type === 'ThisExpression' || !!paramOf(last.argument)?.place && !paramOf(last.argument).written ||
    last.argument?.type === 'CallExpression' && !isMath(last.argument) && called(last.argument, owner).path);
  return fn._takeable = { params: [ ...info.values() ], body, returns, path, touch: touches(body, owner, own), names, nodes, depth, owner, func: null };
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
const nameFor = x => ({ type: 'Identifier', name: `#t${count++}_${x.name.replace(/^#t\d+_/, '')}`, _taken: true, _of: x._of ?? x });
const declare = (kind, id, init) => ({ type: 'VariableDeclaration', kind, declarations: [ { type: 'VariableDeclarator', id, init } ] });
const isSettled = x => x.type === 'Literal' || x.type === 'Identifier' && (x._taken || x._resolvedVariable != null && !x._tdz && !x._tdzCheck && !x._withs);
const isPath = x => x.type === 'ThisExpression' || x.type === 'Identifier' ? true : x.type === 'MemberExpression' && !x.optional && isPath(x.object) && (!x.computed || isIndex(x.property));
const isIndex = x => x.type === 'Literal' || x.type === 'Identifier' || x.type === 'BinaryExpression' && isIndex(x.left) && isIndex(x.right);

// at: { map: what stands for a function's own names (null in the statement itself), self: for its this, owner: the class
// whose method it is }; out: the statements so far; seen: what the statement has read and stored before this, which
// comes after what is taken in here; sure: this is always reached
// null: the call has to stay. One within what is taken in can't, its names are another function's
const STAYS = Symbol();
const inline = (x, f, at, out, seen, sure, value) => {
  const own = [];
  try {
    const result = takeIn(x, f, at, own, seen, sure, value);
    out.push(...own);
    return result;
  } catch (e) {
    if (e !== STAYS || at.map !== null) throw e;
    return STAYS;
  }
};
const takeIn = (x, f, at, out, seen, sure, value) => {
  let self = null, way = NOTHING;
  if (f.func) {
    self = expression(x.callee.object, at, out, seen, sure);
    way = touches(self, at.owner);
    out.push({ type: 'TakenMethod', object: self, name: x.callee.property.name, _func: f.func });
  } else if (x.callee._resolvedVariable.node.type !== 'FunctionDeclaration') out.push({ type: 'TakenHeld', callee: x.callee });
  const args = argumentsOf(x, at, out, both(seen, way), sure), given = args.map(a => touches(a, at.owner)), all = both(way, f.touch, ...given);
  if (conflict(seen, all) || !sure && (all.any || all.writes.size > 0) || conflict(way, both(f.touch, ...given))) throw STAYS;
  const map = new Map();
  f.params.forEach(({ id, fallback, written, place, index }, i) => {
    // (one that may be undefined where there is a default is asked to be a number)
    const a = args[i] ?? fallback;
    // (what is read where the function names it, and not once before)
    if (!written && (isSettled(a) && (!fallback || a.type === 'Literal') || place && isPath(a) || index && !place && isIndex(a)) && (i >= args.length || !conflict(given[i], both(f.touch, ...given.slice(i + 1))))) { map.set(id, a); return; }
    const own = nameFor(id);
    out.push(declare(written ? 'let' : 'const', own, a));
    map.set(id, own);
  });
  return within(f.body, { map, self, owner: f.owner }, out, value ? 'value' : null);
};
const argumentsOf = (x, at, out, seen, sure) => x.arguments.map(y => { const z = expression(y, at, out, seen, sure); seen = both(seen, touches(z, at.owner)); return z; });

// to: null where what is returned is not needed, 'value' where it is given back, else the variable it goes into
const within = (list, at, out, to) => {
  for (let i = 0; i < list.length; i++) {
    const x = list[i];
    if (x.type === 'ReturnStatement') {
      if (!x.argument) return null;
      if (to === null && x.argument.type === 'CallExpression' && !isMath(x.argument)) { effect(x.argument, at, out); return null; }
      const value = expression(x.argument, at, out, NOTHING, true);
      if (to === 'value') return value;
      if (to !== null) out.push({ type: 'ExpressionStatement', expression: { type: 'AssignmentExpression', operator: '=', left: to, right: value } });
        // (a parameter's path is one that the body takes from)
        else if (!isSettled(value) && x.argument.type !== 'Identifier' && x.argument.type !== 'ThisExpression') out.push(declare('const', nameFor({ name: 'unused' }), value));
      return null;
    }
    if (!returnsIn(x)) { statement(x, at, out); continue; }
    if (x.type === 'BlockStatement') return within([ ...x.body, ...list.slice(i + 1) ], at, out, to);
    const [ yes, no ] = ways(list, i), test = expression(x.test, at, out, NOTHING, true), into = to === 'value' ? nameFor({ name: 'result' }) : to, a = [], b = [];
    if (to === 'value') out.push(declare('let', into, null));
    within(yes, at, a, into);
    within(no, at, b, into);
    out.push({ type: 'IfStatement', test, consequent: { type: 'BlockStatement', body: a }, alternate: b.length > 0 ? { type: 'BlockStatement', body: b } : null });
    return to === 'value' ? into : null;
  }
  return null;
};

const target = (x, at, out, seen, sure) => {
  if (x.type === 'MemberExpression') {
    const object = expression(x.object, at, out, seen, sure);
    return { ...x, object, property: x.computed ? expression(x.property, at, out, both(seen, touches(object, at.owner)), sure) : x.property };
  }
  if (x.type !== 'Identifier' && at.map !== null) throw STAYS;
  return x.type === 'Identifier' ? expression(x, at, out, seen, sure) : x;
};
const expression = (x, at, out, seen, sure) => {
  if (!x) return x;
  switch (x.type) {
    case 'Identifier': return at.map?.get(x._resolvedVariable?.node) ?? x;
    case 'ThisExpression': return at.self ?? x;
    case 'MemberExpression': return target(x, at, out, seen, sure);
    case 'UpdateExpression': return { ...x, argument: target(x.argument, at, out, seen, sure) };
    case 'AssignmentExpression': {
      const left = target(x.left, at, out, seen, sure);
      return { ...x, left, right: expression(x.right, at, out, both(seen, touchesOfTarget(left, x.operator, at.owner)), sure) };
    }
    case 'SequenceExpression': return { ...x, expressions: x.expressions.map(y => { const z = expression(y, at, out, seen, sure); seen = both(seen, touches(z, at.owner)); return z; }) };
    case 'CallExpression': {
      if (isMath(x)) return { ...x, arguments: argumentsOf(x, at, out, seen, sure) };
      const f = called(x, at.owner), y = f && f.returns === 'value' && fits(f) ? inline(x, f, at, out, seen, sure, true) : STAYS;
      if (y !== STAYS) return y;
      if (at.map !== null) throw STAYS;
      return { ...x, arguments: argumentsOf(x, at, out, both(seen, touches(x.callee, at.owner)), sure) };
    }
  }
  const parts = EXPRESSIONS[x.type];
  if (!parts) return x;
  const y = { ...x };
  parts.forEach((k, i) => {
    y[k] = expression(x[k], at, out, seen, sure && (i === 0 || x.type === 'BinaryExpression'));
    seen = both(seen, touches(y[k], at.owner));
  });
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
      const test = expression(e.left, at, out, NOTHING, true);
      return some(e.operator === '&&' ? test : { type: 'UnaryExpression', operator: '!', prefix: true, argument: test }, e.right);
    }
    case 'ConditionalExpression': return some(expression(e.test, at, out, NOTHING, true), e.consequent, e.alternate);
    case 'AssignmentExpression': {
      out.push({ type: 'ExpressionStatement', expression: expression(e, at, out, NOTHING, true) });
      return;
    }
    case 'CallExpression': {
      const f = isMath(e) ? null : called(e, at.owner);
      if (!f || !fits(f)) break;
      if (inline(e, f, at, out, NOTHING, true, false) !== STAYS) return;
      break;
    }
  }
  out.push({ type: 'ExpressionStatement', expression: expression(e, at, out, NOTHING, true) });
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
      const init = expression(d.init, at, out, NOTHING, true);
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
      const test = expression(x.test, at, out, NOTHING, true);
      out.push({ ...x, test, consequent: block(x.consequent, at), alternate: block(x.alternate, at) });
      return;
    }
    case 'ReturnStatement': out.push({ ...x, argument: expression(x.argument, at, out, NOTHING, true) }); return;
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
