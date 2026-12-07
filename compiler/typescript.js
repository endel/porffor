// enums, namespaces, parameter properties and import aliases as tsc emits them
import { patternNames, lexicalNames, varNames, qualify, without, SKIP_KEYS, ident, literal, varDecl, call } from './modules.js';
import { TYPES } from './types.js';

const index = (object, property) => ({ type: 'MemberExpression', object: ident(object), property, computed: true, optional: false });
const member = (object, name) => index(object, literal(name));
const assign = (left, right) => ({ type: 'AssignmentExpression', operator: '=', left, right });
const exprStmt = expression => ({ type: 'ExpressionStatement', expression });

const TYPE_ONLY = new Set([ 'TSInterfaceDeclaration', 'TSTypeAliasDeclaration', 'TSDeclareFunction', 'TSNamespaceExportDeclaration' ]);

const constant = (node, values, self) => {
  switch (node.type) {
    case 'Literal':
      return typeof node.value === 'number' || typeof node.value === 'string' ? node.value : undefined;

    case 'TemplateLiteral': {
      let out = node.quasis[0].value.cooked;
      for (let i = 0; i < node.expressions.length; i++) {
        const v = constant(node.expressions[i], values, self);
        if (v === undefined) return;
        out += v + node.quasis[i + 1].value.cooked;
      }
      return out;
    }

    case 'Identifier':
      return values.get(node.name);

    case 'MemberExpression':
      if (node.object.type === 'Identifier' && node.object.name === self) return values.get(node.computed ? node.property.value : node.property.name);
      return;

    case 'UnaryExpression': {
      const v = constant(node.argument, values, self);
      if (typeof v !== 'number') return;
      if (node.operator === '-') return -v;
      if (node.operator === '+') return v;
      if (node.operator === '~') return ~v;
      return;
    }

    case 'BinaryExpression': {
      const l = constant(node.left, values, self), r = constant(node.right, values, self);
      if (l === undefined || r === undefined) return;
      if (node.operator === '+') return l + r;
      if (typeof l === 'string' || typeof r === 'string') return;
      switch (node.operator) {
        case '-': return l - r;
        case '*': return l * r;
        case '/': return l / r;
        case '%': return l % r;
        case '**': return l ** r;
        case '<<': return l << r;
        case '>>': return l >> r;
        case '>>>': return l >>> r;
        case '&': return l & r;
        case '|': return l | r;
        case '^': return l ^ r;
      }
    }
  }
};

// (function (param) { body })(name || (name = {}))
const scopeFunction = (name, param, body, ns, merged) => {
  const target = ns ? () => member(ns, name) : () => ident(name);
  let arg = merged ? ident(name) : { type: 'LogicalExpression', operator: '||', left: target(), right: assign(target(), { type: 'ObjectExpression', properties: [] }) };
  if (ns && !merged) arg = assign(ident(name), arg);
  return exprStmt({
    type: 'CallExpression', optional: false, arguments: [ arg ],
    callee: { type: 'FunctionExpression', id: null, params: [ ident(param) ], generator: false, async: false, expression: false, body: { type: 'BlockStatement', body } }
  });
};

const enumBody = (node, values, param) => {
  const self = node.id.name;
  const names = new Set([ ...values.keys(), ...node.members.map(x => x.id.name ?? x.id.value) ]);
  const body = [];
  let next = 0, prev;
  for (const x of node.members) {
    const name = x.id.name ?? x.id.value;
    const value = x.initializer ? constant(x.initializer, values, self) : next;
    let init = literal(value);
    // computed, or one more than a computed member
    if (value === undefined) init = x.initializer ? qualify(walk(x.initializer), names, x => member(param, x.name))
      : { type: 'BinaryExpression', operator: '+', left: member(param, prev), right: literal(1) };

    // numeric members map back to their name
    body.push(exprStmt(typeof value === 'string' ? assign(member(param, name), init) : assign(index(param, assign(member(param, name), init)), literal(name))));
    values.set(name, value);
    prev = name;
    next = typeof value === 'number' ? value + 1 : undefined;
  }
  return body;
};

const instantiated = node => node.body.type === 'TSModuleDeclaration' ? instantiated(node.body) : node.body.body.some(x => {
  if (x.type === 'ExportNamedDeclaration') x = x.declaration;
  // declared values still instantiate
  if (!x || TYPE_ONLY.has(x.type)) return false;
  if (x.type === 'TSModuleDeclaration') return instantiated(x);
  if (x.type === 'TSImportEqualsDeclaration') return x.isExport;
  return true;
});

const exportedNames = node => {
  if (node.body.type === 'TSModuleDeclaration') return [ node.body.id.name ];
  const out = [];
  for (const x of node.body.body) {
    const decl = x.type === 'ExportNamedDeclaration' ? x.declaration : x.type === 'TSImportEqualsDeclaration' && x.isExport ? x : null;
    // types are not namespace members at runtime
    if (!decl || TYPE_ONLY.has(decl.type) || decl.importKind === 'type' || (decl.type === 'TSModuleDeclaration' && !instantiated(decl))) continue;
    if (decl.type === 'VariableDeclaration') for (const d of decl.declarations) patternNames(d.id, out);
      else if (decl.id) out.push(decl.id.name);
  }
  return out;
};

const entityName = node => node.type === 'TSQualifiedName'
  ? { type: 'MemberExpression', object: entityName(node.left), property: node.right, computed: false, optional: false }
  : node;

// ns: the namespace's param when inside one
const lowerList = (list, top, ns) => {
  const kind = top ? 'var' : 'let';
  const declared = new Set(), functions = new Set(), enums = new Map(), namespaces = new Map();
  for (const node of list) {
    const x = node.type === 'ExportNamedDeclaration' ? node.declaration : node;
    if (x?.type === 'TSModuleDeclaration' && x.id.type === 'Identifier') namespaces.set(x.id.name, [ ...namespaces.get(x.id.name) ?? [], ...exportedNames(x) ]);
  }

  const out = [];
  for (const node of list) {
    const exported = node.type === 'ExportNamedDeclaration' && node.declaration != null;
    const x = exported ? node.declaration : node;
    if (x.declare || TYPE_ONLY.has(x.type)) continue;

    // declared by the first merged declaration
    const declare = name => {
      if (declared.has(name)) return;
      declared.add(name);
      const decl = varDecl(kind, name);
      out.push(exported && !ns ? { ...node, declaration: decl } : decl);
    };

    switch (x.type) {
      case 'TSEnumDeclaration': {
        const name = x.id.name, param = `#enum_${name}`;
        declare(name);
        if (!enums.has(name)) enums.set(name, new Map());
        out.push(scopeFunction(name, param, enumBody(x, enums.get(name), param), exported && ns));
        continue;
      }

      case 'TSModuleDeclaration': {
        if (x.global || x.id.type !== 'Identifier' || !instantiated(x)) continue;
        const name = x.id.name, param = `#ns_${name}${x.start}`;
        declare(name);
        const inner = x.body.type === 'TSModuleDeclaration' ? [ { type: 'ExportNamedDeclaration', declaration: x.body, specifiers: [] } ] : x.body.body;
        const body = lowerList(inner, false, param);
        qualify(body, without(new Set(namespaces.get(name)), varNames(body, lexicalNames(body, []))), x => member(param, x.name));
        out.push(scopeFunction(name, param, body, exported && ns, functions.has(name)));
        continue;
      }

      // commonjs as tsc emits it, in an es module its default and what require gives
      case 'TSExportAssignment':
        if (!list.some(x => x.type === 'ImportDeclaration' || x.type.startsWith('Export'))) {
          out.push(exprStmt(assign(member('module', 'exports'), walk(x.expression))));
          continue;
        }
        out.push(varDecl('const', '#export', walk(x.expression)), { type: 'ExportNamedDeclaration', declaration: null, source: null, attributes: [],
          specifiers: [ 'default', 'module.exports' ].map(name => ({ type: 'ExportSpecifier', local: ident('#export'), exported: literal(name) })) });
        continue;

      case 'TSImportEqualsDeclaration': {
        if (x.importKind === 'type') continue;
        const value = x.moduleReference.type === 'TSExternalModuleReference' ? call('require', [ x.moduleReference.expression ]) : entityName(x.moduleReference);
        if (x.isExport && ns) out.push(exprStmt(assign(member(ns, x.id.name), value)));
          else if (x.isExport) out.push({ type: 'ExportNamedDeclaration', declaration: varDecl('var', x.id.name, value), specifiers: [], source: null, attributes: [] });
          else out.push({ ...varDecl('var', x.id.name, value), _alias: x.id.name });
        continue;
      }

      case 'ClassDeclaration':
      case 'FunctionDeclaration':
        declared.add(x.id.name);
        functions.add(x.id.name);
        break;
    }

    walk(x);
    if (!exported || !ns) {
      out.push(node);
      continue;
    }

    // namespace exports are properties of it
    if (x.type === 'VariableDeclaration') {
      for (const d of x.declarations) if (d.init) out.push(exprStmt(assign(d.id, d.init)));
    } else {
      out.push(x, exprStmt(assign(member(ns, x.id.name), ident(x.id.name))));
    }
  }
  // aliases only used as types are dropped
  const aliases = new Map(out.filter(x => x._alias).map(x => [ x._alias, x ]));
  const names = new Set(aliases.keys()), used = new Set();
  const use = node => qualify(node, names, x => {
    if (!used.has(x.name)) {
      used.add(x.name);
      use(aliases.get(x.name).declarations[0].init);
    }
    return x;
  });
  use(out.filter(x => !x._alias));
  return out.filter(x => !x._alias || used.has(x._alias));
};

const parameterProperties = cls => {
  const ctor = cls.body.body.find(x => x.kind === 'constructor')?.value;
  if (!ctor) return;

  const names = [];
  ctor.params = ctor.params.map(x => {
    if (x.type !== 'TSParameterProperty') return x;
    names.push((x.parameter.left ?? x.parameter).name);
    return x.parameter;
  });
  if (names.length === 0) return;

  // after super(), which may be in a try block
  const superCall = list => {
    for (let i = 0; i < list.length; i++) {
      if (list[i].type === 'ExpressionStatement' && list[i].expression.type === 'CallExpression' && list[i].expression.callee.type === 'Super') return [ list, i + 1 ];
      if (list[i].type === 'TryStatement') {
        const found = superCall(list[i].block.body);
        if (found) return found;
      }
    }
  };
  const [ body, i ] = superCall(ctor.body.body) ?? [ ctor.body.body, 0 ];
  body.splice(i, 0, ...names.map(x => exprStmt(assign({ type: 'MemberExpression', object: { type: 'ThisExpression' }, property: ident(x), computed: false, optional: false }, ident(x)))));
  cls.body.body.unshift(...names.map(x => ({ type: 'PropertyDefinition', key: ident(x), value: null, computed: false, static: false, decorators: [] })));
};

// What a program's own types say of the values read out of its objects. `pose.yaw` where the parameter is a
// `BirdPose` and the interface says `yaw: number`, `this.f32` in a method of the class that says
// `private f32: Float32Array`, `sp.wing.span` through two of them: the read is what the declaration says, as
// `(pose.yaw as number)` would say it, and so is a method's call where its return type is written. Believed as any
// annotation is (TypeScript checks none of it at run time), for the types a value's tag tells apart (numbers,
// booleans, arrays, typed arrays), through the classes, interfaces and type literals of this module and of the
// TypeScript modules it imports them from. Never believed: the value of an optional member or of one that may be
// null (the object behind one still is what its type says, or the read throws), an element read by index (past
// the end there is none), anything in a chain with `?.`, a field declared with `!`.
// --no-member-types turns it off.
const TYPED_ARRAYS = new Set([ 'Int8Array', 'Uint8Array', 'Uint8ClampedArray', 'Int16Array', 'Uint16Array', 'Int32Array', 'Uint32Array', 'Float32Array', 'Float64Array' ]);
const NULLISH = new Set([ 'TSNullKeyword', 'TSUndefinedKeyword', 'TSVoidKeyword' ]);
const NUMBER = { type: 'TSNumberKeyword' }, BOOLEAN = { type: 'TSBooleanKeyword' };
const ANY_ARRAY = { type: 'TSArrayType', elementType: { type: 'TSAnyKeyword' } };
const typeNamed = name => ({ type: 'TSTypeReference', typeName: { type: 'Identifier', name }, typeParameters: null });
const MAP_TYPES = { Map: typeNamed('Map'), ReadonlyMap: typeNamed('Map'), WeakMap: typeNamed('WeakMap') }, SET_TYPES = { Set: typeNamed('Set'), ReadonlySet: typeNamed('Set') };
const NAMED_TYPES = new Set([ 'TSInterfaceDeclaration', 'TSTypeAliasDeclaration', 'ClassDeclaration', 'ClassExpression', 'TSEnumDeclaration', 'TSModuleDeclaration', 'TSImportEqualsDeclaration' ]);
const TS_WRAPPED = new Set([ 'TSAsExpression', 'TSNonNullExpression', 'TSSatisfiesExpression', 'TSTypeAssertion', 'ParenthesizedExpression' ]);
// an array's methods that hand its elements to a function, and which of the function's parameters get one
const ELEMENT_CALLBACKS = new Map([ ...[ 'forEach', 'map', 'filter', 'some', 'every', 'find', 'findIndex', 'findLast', 'findLastIndex', 'flatMap' ].map(x => [ x, [ true ] ]),
  [ 'sort', [ true, true ] ], [ 'toSorted', [ true, true ] ], [ 'reduce', [ false, true ] ], [ 'reduceRight', [ false, true ] ] ]);
const exported = x => (x.type === 'ExportNamedDeclaration' || x.type === 'ExportDefaultDeclaration') && x.declaration ? x.declaration : x;
const nameOf = x => x?.name ?? x?.value;

// PORF_MEMBER_TYPES=1 at compile time: how many reads and calls were said to be something, and how many went
// through a type of another module that could not be followed, by the type's name
const memberStats = process.env.PORF_MEMBER_TYPES ? { said: 0, imported: new Map() } : null;
if (memberStats) process.on('exit', () => {
  const names = [ ...memberStats.imported ].sort((a, b) => b[1] - a[1]);
  console.error(`porffor: member types: ${memberStats.said} reads and calls said, ${names.reduce((n, x) => n + x[1], 0)} through an imported type not followed: ${names.slice(0, 24).map(x => x.join(' ')).join(', ')}`);
});

// a shape is what an object of one type holds. members: name to a type node, or null where there is none to
// believe; methods: name to the function or the signature; bases by name; home: the module whose names its type
// nodes are written in
// a member or a method by name, through the bases: { node, home }, or null (not known, or nothing to believe)
const findMember = (s, name, which, depth = 0) => {
  if (s.members.has(name) || s.methods.has(name)) {
    const node = s[which].get(name);
    return node ? { node, home: s.home } : null;
  }
  if (s.open || depth > 12) return null;
  for (const b of s.bases) {
    // (a base that is not followed could declare it)
    const base = s.home.baseShape(b, s.cls);
    if (!base) return null;
    if (base.members.has(name) || base.methods.has(name) || base.bases.length > 0 || base.open) return findMember(base, name, which, depth + 1);
  }
  return null;
};
// (what may be null or missing: the value is not believed, the object behind it is)
const nullable = t => t && (t.shape || t.element || t.tuple || t.got || t.of || t.each || t.imported) ? { shape: t.shape, element: t.element, tuple: t.tuple, got: t.got, of: t.of, each: t.each, record: t.record, imported: t.imported } : null;
// a tuple's element at an index written as a number: what the tuple says is there. Unlike an array's element it
// cannot be past the end, as far as the types go; nothing after a rest element, and an optional one may be missing
const tupleElement = (t, index) => {
  if (!t?.tuple || index?.type !== 'Literal' || !Number.isInteger(index.value) || index.value < 0 || index.value >= t.tuple.nodes.length) return null;
  for (let i = 0; i <= index.value; i++) if (t.tuple.nodes[i]?.type === 'TSRestType') return null;
  let x = t.tuple.nodes[index.value];
  if (x?.type === 'TSNamedTupleMember') {
    if (x.optional) return null;
    x = x.elementType;
  }
  return x ? t.tuple.home.resolve(x) : null;
};
// a type written in some module to what is known of a value of it that may be missing
const valueOf = x => x ? nullable(x.home.resolve(x.node)) : null;
const elementOf = t => valueOf(t?.element);
// what a loop over it, or its forEach, hands out: an array's elements, a Set's values, an iterator's
const eachOf = t => t?.record ? null : valueOf(t?.element ?? t?.of ?? t?.each);
// an array's methods that give one of its elements, and those that give an array of the same
const ELEMENT_RESULTS = new Set([ 'at', 'pop', 'shift', 'find', 'findLast' ]);
const SAME_ELEMENTS = new Set([ 'slice', 'filter', 'concat', 'reverse', 'sort', 'toSorted', 'toReversed', 'toSpliced', 'splice' ]);

// a module's types. typesOf(specifier) gives another module's, or nothing
const moduleTypes = (program, typesOf) => {
  // names: what the module's top level declares or imports, and what is declared below it (a type parameter, a
  // type or a class inside a function), which may hide a type of the same name
  const declared = new Set(), shadowed = new Set(), shapes = new Map(), topClasses = new Set();
  // (values: the names the top level binds as values. A name that is none of them, nor bound by a scope, is the
  // language's own: an interface Map beside `new Map()` is not what that makes)
  const imports = new Map(), exports = new Map(), stars = [], values = new Set();
  const classShapes = new WeakMap(), literalShapes = new WeakMap();
  const home = {};

  const newShape = () => ({ members: new Map(), methods: new Map(), bases: [], home });
  const keyName = x => x.computed ? null : x.key?.type === 'Identifier' ? x.key.name : x.key?.type === 'Literal' && typeof x.key.value === 'string' ? x.key.value : null;
  const setMember = (s, name, type) => { s.members.set(name, s.members.has(name) || s.methods.has(name) ? null : type ?? null); };
  const setMethod = (s, name, fn) => {
    s.methods.set(name, s.methods.has(name) || s.members.has(name) ? null : fn ?? null);
    if (s.members.has(name)) s.members.set(name, null);
  };
  const neither = (s, name) => { s.members.set(name, null); s.methods.set(name, null); };
  const optional = type => type ? { type: 'TSOptionalType', typeAnnotation: type } : null;

  // what TypeScript infers of a field from its initializer, where that is plain
  const initType = (value, top) => {
    if (!value) return null;
    const v = value.type === 'UnaryExpression' && (value.operator === '-' || value.operator === '+') ? value.argument : value;
    if (v.type === 'Literal' && typeof v.value === 'number') return NUMBER;
    if (value.type === 'Literal' && typeof value.value === 'boolean') return BOOLEAN;
    if (value.type === 'ArrayExpression') return ANY_ARRAY;
    if (value.type === 'TSAsExpression' && value.typeAnnotation?.typeName?.name !== 'const') return value.typeAnnotation;
    // (below the top level the name could be a variable of the function around the class)
    if (top && value.type === 'NewExpression' && value.callee.type === 'Identifier') return { type: 'NewOf', callee: value.callee, typeParameters: value.typeParameters ?? null };
    return null;
  };

  const addSignatures = (s, members) => {
    for (const x of members) {
      const name = keyName(x);
      if (name == null) continue;
      if (x.type === 'TSPropertySignature') setMember(s, name, x.optional ? optional(x.typeAnnotation) : x.typeAnnotation);
        else if (x.type === 'TSMethodSignature' && x.kind === 'get') setMember(s, name, x.returnType);
        else if (x.type === 'TSMethodSignature' && x.kind === 'method' && !x.optional) setMethod(s, name, x);
        else if (!(x.type === 'TSMethodSignature' && x.kind === 'set')) neither(s, name);
    }
  };

  const classShape = (cls, top) => {
    let s = classShapes.get(cls);
    if (s) return s;
    classShapes.set(cls, s = newShape());
    s.cls = true;
    // (a class below the top level could extend a variable of that name)
    if (top && cls.superClass?.type === 'Identifier') s.bases.push(cls.superClass.name);
      else if (cls.superClass) s.open = true;
    for (const x of cls.body.body) {
      if (x.static || x.type === 'StaticBlock') continue;
      if (x.type === 'MethodDefinition' && x.kind === 'constructor') {
        for (const p of x.value.params) {
          if (p.type !== 'TSParameterProperty') continue;
          const q = p.parameter, id = q.type === 'AssignmentPattern' ? q.left : q;
          if (id.type !== 'Identifier') continue;
          const type = id.typeAnnotation ?? q.typeAnnotation ?? initType(q.right, top);
          setMember(s, id.name, id.optional ? optional(type) : type);
        }
        continue;
      }
      const name = keyName(x);
      if (name == null) continue;
      if (x.type === 'PropertyDefinition') setMember(s, name, x.definite || x.declare ? null : x.optional ? optional(x.typeAnnotation) : x.typeAnnotation ?? initType(x.value, top));
        else if (x.type === 'MethodDefinition' && x.kind === 'get') setMember(s, name, x.value.returnType);
        else if (x.type === 'MethodDefinition' && x.kind === 'method' && x.value?.body) setMethod(s, name, x.value);
        else if (!(x.type === 'MethodDefinition' && x.kind === 'set')) neither(s, name);
    }
    return s;
  };

  // a type's name to what is known of a value of it; undefined where the module has no such name
  const named = (name, depth = 0) => {
    if (depth > 12) return null;
    if (shapes.has(name)) {
      const s = shapes.get(name);
      return !s ? null : s.alias ? resolve(s.alias, depth + 1) : { shape: s };
    }
    if (imports.has(name)) {
      const from = imports.get(name);
      return typesOf?.(from.source)?.exported(from.name, depth + 1) ?? { imported: name };
    }
    return declared.has(name) ? null : undefined;
  };
  // what another module gets under one of this module's exported names
  const exportedType = (name, depth = 0) => {
    if (depth > 12) return null;
    const e = exports.get(name);
    if (e) return e.source ? typesOf?.(e.source)?.exported(e.name, depth + 1) ?? null : shadowed.has(e.local) ? null : named(e.local, depth + 1) ?? null;
    for (const source of stars) {
      const t = typesOf?.(source)?.exported(name, depth + 1);
      if (t) return t;
    }
    return null;
  };

  // a type node to what is known of a value of it: { wrap: the type to say of a read, shape, element: of an array }
  const unwrap = a => {
    while (a && (a.type === 'TSTypeAnnotation' || a.type === 'TSParenthesizedType' || (a.type === 'TSTypeOperator' && a.operator === 'readonly'))) a = a.typeAnnotation;
    return a;
  };
  const resolve = (a, depth = 0) => {
    a = unwrap(a);
    if (!a || depth > 12) return null;
    switch (a.type) {
      case 'TSNumberKeyword': case 'TSBooleanKeyword': return { wrap: a };
      case 'TSArrayType': return { wrap: a, element: { node: a.elementType, home } };
      case 'TSTupleType': return { wrap: ANY_ARRAY, tuple: { nodes: a.elementTypes ?? [], home } };
      case 'TSOptionalType': return nullable(resolve(a.typeAnnotation, depth + 1));
      case 'TSUnionType': {
        const rest = a.types.filter(x => !NULLISH.has(unwrap(x)?.type));
        return rest.length === 1 && rest.length < a.types.length ? nullable(resolve(rest[0], depth + 1)) : null;
      }
      case 'TSTypeLiteral': {
        let s = literalShapes.get(a);
        if (!s) {
          literalShapes.set(a, s = newShape());
          addSignatures(s, a.members);
        }
        return { shape: s };
      }
      case 'TSTypeReference': {
        if (a.typeName?.type !== 'Identifier') return null;
        const name = a.typeName._name ?? a.typeName.name;
        if (shadowed.has(name)) return null;
        const t = named(name, depth + 1);
        if (t !== undefined) return t;
        return builtin(a);
      }
      // what `new X<...>()` makes, X read as a value at the module's top level
      case 'NewOf': {
        const name = a.callee.name;
        if (!values.has(name)) return builtin({ type: 'TSTypeReference', typeName: a.callee, typeParameters: a.typeParameters });
        const scope = top();
        const v = !scope ? null : scope.vars.has(name) ? scope.vars.get(name) : importValue(name);
        return v?.class ? { shape: v.class } : null;
      }
    }
    return null;
  };
  // one of the language's own types, by a reference to it
  const builtin = a => {
    const name = a.typeName.name, args = a.typeParameters?.params;
    if (TYPED_ARRAYS.has(name)) return { wrap: a };
    if ((name === 'Array' || name === 'ReadonlyArray') && args?.length === 1) return { wrap: { type: 'TSArrayType', elementType: args[0] }, element: { node: args[0], home } };
    // (a class that extends Map or Set makes Maps and Sets, to the compiler too)
    if (Object.hasOwn(MAP_TYPES, name) && args?.length === 2) return { wrap: MAP_TYPES[name], got: { node: args[1], home } };
    if (Object.hasOwn(SET_TYPES, name) && args?.length === 1) return { wrap: SET_TYPES[name], of: { node: args[0], home } };
    if (name === 'Record' && args?.length === 2) return { element: { node: args[1], home }, record: true };
    return null;
  };

  // values: scopes. A name a scope declares hides the same name outside from the start of the scope, and says
  // nothing until its declaration does. A scope's value: what resolve gives, or { class: shape }, or { fn, home }
  const importValues = new Map();
  const importValue = (name, depth = 0) => {
    if (!imports.has(name)) return undefined;
    if (depth > 12) return null;
    if (!importValues.has(name)) {
      // (a circle of imports finds nothing)
      importValues.set(name, null);
      const from = imports.get(name);
      importValues.set(name, typesOf?.(from.source)?.exportedValue(from.name, depth + 1) ?? null);
    }
    return importValues.get(name);
  };
  const lookup = (scope, name) => {
    for (let s = scope; s; s = s.parent) if (s.vars.has(name)) return s.vars.get(name);
    return importValue(name);
  };

  const typeOf = (node, ctx, depth = 0) => {
    if (!node || depth > 24) return null;
    switch (node.type) {
      case 'Identifier': {
        const v = lookup(ctx.scope, node.name);
        return v && !v.class && !v.fn ? v : null;
      }
      case 'ThisExpression': return ctx.self ? { shape: ctx.self } : null;
      case 'TSNonNullExpression': case 'TSSatisfiesExpression': case 'ParenthesizedExpression': return typeOf(node.expression, ctx, depth + 1);
      case 'TSAsExpression': case 'TSTypeAssertion': return node._said ?? resolve(node.typeAnnotation);
      case 'NewExpression': {
        if (node.callee.type !== 'Identifier') return null;
        const v = lookup(ctx.scope, node.callee.name);
        // (bound nowhere: the language's own, a Map of what its type arguments say)
        if (v === undefined) return builtin({ type: 'TSTypeReference', typeName: node.callee, typeParameters: node.typeParameters ?? null });
        return v?.class ? { shape: v.class } : null;
      }
      case 'CallExpression': {
        if (node.optional) return null;
        let f = null;
        if (node.callee.type === 'Identifier') {
          const v = lookup(ctx.scope, node.callee.name);
          if (v?.fn) f = { node: v.fn, home: v.home };
        } else if (node.callee.type === 'MemberExpression' && !node.callee.computed && !node.callee.optional && node.callee.property.type === 'Identifier') {
          const t = typeOf(node.callee.object, ctx, depth + 1), name = node.callee.property.name;
          if (t?.shape) f = findMember(t.shape, name, 'methods');
            else if (t?.got) return name === 'get' ? valueOf(t.got) : name === 'values' ? { each: t.got } : null;
            else if (t?.of) return name === 'values' || name === 'keys' ? { each: t.of } : null;
            else if (t?.element && !t.record) return ELEMENT_RESULTS.has(name) ? elementOf(t) : SAME_ELEMENTS.has(name) ? { element: t.element } : name === 'values' ? { each: t.element } : null;
        }
        return f && !f.node.async && !f.node.generator ? f.home.resolve(f.node.returnType) : null;
      }
      case 'MemberExpression': {
        if (node.optional) return null;
        const t = typeOf(node.object, ctx, depth + 1);
        if (!t) return null;
        if (node.computed) return tupleElement(t, node.property) ?? elementOf(t);
        if (memberStats && t.imported && depth === 0) memberStats.imported.set(t.imported, (memberStats.imported.get(t.imported) ?? 0) + 1);
        if (node.property.type !== 'Identifier' || !t.shape) return null;
        const m = findMember(t.shape, node.property.name, 'members');
        return m ? m.home.resolve(m.node) : null;
      }
    }
    return null;
  };

  const blockScope = (list, ctx, top) => {
    const scope = { vars: new Map(), parent: ctx.scope }, inner = { scope, self: ctx.self };
    const stmts = list.map(exported);
    for (const name of lexicalNames(stmts, [])) scope.vars.set(name, null);
    if (top) for (const name of varNames(list, [])) scope.vars.set(name, null);
    for (const x of stmts) {
      if ((NAMED_TYPES.has(x.type) || x.type === 'TSDeclareFunction') && x.id?.name && x.type !== 'ClassDeclaration') scope.vars.set(x.id.name, null);
      if (x.type === 'FunctionDeclaration' && x.id) scope.vars.set(x.id.name, { fn: x, home });
      if (x.type === 'ClassDeclaration' && x.id) scope.vars.set(x.id.name, x.declare ? null : { class: classShape(x, top) });
    }
    for (const x of stmts) {
      if (x.type !== 'VariableDeclaration' || x.kind === 'var') continue;
      for (const d of x.declarations) {
        if (d.id.type !== 'Identifier') continue;
        const fn = d.init && x.kind === 'const' && !d.id.typeAnnotation && (d.init.type === 'ArrowFunctionExpression' || d.init.type === 'FunctionExpression') ? d.init : null;
        scope.vars.set(d.id.name, fn ? { fn, home } : d.id.typeAnnotation ? resolve(d.id.typeAnnotation) : d.init ? typeOf(d.init, inner) : null);
      }
    }
    return inner;
  };

  // the module's own top level, made when first asked for
  let topScope = null, building = false;
  const top = () => {
    if (topScope || building) return topScope;
    building = true;
    topScope = blockScope(program.body, { scope: null, self: null }, true).scope;
    building = false;
    return topScope;
  };
  // what another module gets under one of this module's exported names, as a value
  const exportedValue = (name, depth = 0) => {
    if (depth > 12) return null;
    const e = exports.get(name);
    if (e) {
      if (e.source) return typesOf?.(e.source)?.exportedValue(e.name, depth + 1) ?? null;
      const scope = top();
      return !scope ? null : scope.vars.has(e.local) ? scope.vars.get(e.local) : importValue(e.local, depth + 1) ?? null;
    }
    for (const source of stars) {
      const v = typesOf?.(source)?.exportedValue(name, depth + 1);
      if (v) return v;
    }
    return null;
  };

  // given: what the call a function is written in hands its parameters, where they do not say themselves
  const functionScope = (fn, ctx, self, given) => {
    const scope = { vars: new Map(), parent: ctx.scope };
    if (fn.id && fn.type !== 'FunctionDeclaration') scope.vars.set(fn.id.name, null);
    for (let i = 0; i < fn.params.length; i++) {
      let p = fn.params[i];
      if (p.type === 'TSParameterProperty') p = p.parameter;
      const id = p.type === 'AssignmentPattern' ? p.left : p.type === 'RestElement' ? p.argument : p;
      for (const name of patternNames(id, [])) scope.vars.set(name, null);
      if (id.type === 'Identifier' && id.typeAnnotation) {
        const t = resolve(id.typeAnnotation);
        scope.vars.set(id.name, id.optional ? nullable(t) : t);
      } else if (id === p && id.type === 'Identifier' && given?.[i]) scope.vars.set(id.name, given[i]);
    }
    if (fn.type !== 'ArrowFunctionExpression') scope.vars.set('arguments', null);
    // (a var of a parameter's name is the parameter, and may be given anything)
    if (fn.body?.type === 'BlockStatement') for (const name of varNames(fn.body.body, [])) scope.vars.set(name, null);
    return { scope, self };
  };

  // the reads: only the module being compiled is changed
  const as = (node, t) => {
    if (memberStats) memberStats.said++;
    const said = { type: 'TSAsExpression', start: node.start, end: node.end, expression: node, typeAnnotation: t.wrap };
    // (kept from every walk over the program: it is not part of it)
    Object.defineProperty(said, '_said', { value: t, enumerable: false });
    return said;
  };

  const visitList = (list, ctx) => {
    const inner = blockScope(list, ctx, false);
    for (let i = 0; i < list.length; i++) list[i] = visit(list[i], inner);
  };

  const visitFunction = (fn, ctx, self, given = null) => {
    const inner = functionScope(fn, ctx, self, given);
    for (let i = 0; i < fn.params.length; i++) fn.params[i] = visit(fn.params[i], inner);
    if (fn.body?.type === 'BlockStatement') visitList(fn.body.body, inner);
      else if (fn.body) fn.body = visit(fn.body, inner);
    return fn;
  };

  const visitClass = (cls, ctx) => {
    const s = classShape(cls, topClasses.has(cls));
    cls.superClass = visit(cls.superClass, ctx);
    if (cls.decorators) visit(cls.decorators, ctx);
    const scope = { vars: new Map(), parent: ctx.scope };
    if (cls.id && cls.type === 'ClassExpression') scope.vars.set(cls.id.name, { class: s });
    for (const x of cls.body.body) {
      if (x.computed) x.key = visit(x.key, ctx);
      if (x.decorators) visit(x.decorators, ctx);
      const self = x.static ? null : s;
      if (x.type === 'StaticBlock') {
        const own = { vars: new Map(), parent: scope };
        for (const name of varNames(x.body, [])) own.vars.set(name, null);
        visitList(x.body, { scope: own, self: null });
      } else if (x.type === 'MethodDefinition' && x.value) visitFunction(x.value, { scope, self: null }, self);
        else if ((x.type === 'PropertyDefinition' || x.type === 'AccessorProperty') && x.value) x.value = visit(x.value, { scope: { vars: new Map([ [ 'arguments', null ] ]), parent: scope }, self });
    }
    return cls;
  };

  // what is assigned to, counted or deleted stays as written; what it is found through is read
  const written = (node, ctx) => {
    if (!node) return node;
    if (node.type === 'MemberExpression') {
      node.object = visit(node.object, ctx);
      if (node.computed) node.property = visit(node.property, ctx);
    } else if (TS_WRAPPED.has(node.type)) node.expression = written(node.expression, ctx);
    return node;
  };

  // a chain with `?.` in it ends early with undefined: nothing along it is said to be anything
  const spine = (node, ctx) => {
    if (!node) return node;
    if (node.type === 'MemberExpression') {
      node.object = spine(node.object, ctx);
      if (node.computed) node.property = visit(node.property, ctx);
      return node;
    }
    if (node.type === 'CallExpression') {
      node.callee = spine(node.callee, ctx);
      node.arguments = visit(node.arguments, ctx);
      return node;
    }
    if (TS_WRAPPED.has(node.type)) {
      node.expression = spine(node.expression, ctx);
      return node;
    }
    return visit(node, ctx);
  };

  const visit = (node, ctx) => {
    if (!node || typeof node !== 'object') return node;
    if (Array.isArray(node)) {
      for (let i = 0; i < node.length; i++) node[i] = visit(node[i], ctx);
      return node;
    }

    switch (node.type) {
      case 'TSInterfaceDeclaration': case 'TSTypeAliasDeclaration': case 'TSDeclareFunction': case 'TSEnumDeclaration': case 'ImportDeclaration':
        return node;

      case 'FunctionDeclaration': case 'FunctionExpression': return visitFunction(node, ctx, null);
      case 'ArrowFunctionExpression': return visitFunction(node, ctx, ctx.self);
      case 'ClassDeclaration': case 'ClassExpression': return visitClass(node, ctx);

      case 'BlockStatement': case 'TSModuleBlock':
        visitList(node.body, ctx);
        return node;

      case 'SwitchStatement': {
        node.discriminant = visit(node.discriminant, ctx);
        const inner = blockScope(node.cases.flatMap(x => x.consequent), ctx, false);
        for (const x of node.cases) {
          x.test = visit(x.test, inner);
          visit(x.consequent, inner);
        }
        return node;
      }

      case 'ForStatement': {
        const inner = node.init?.type === 'VariableDeclaration' ? blockScope([ node.init ], ctx, false) : ctx;
        node.init = visit(node.init, inner);
        node.test = visit(node.test, inner);
        node.update = visit(node.update, inner);
        node.body = visit(node.body, inner);
        return node;
      }

      case 'ForInStatement': case 'ForOfStatement': {
        node.right = visit(node.right, ctx);
        let inner = ctx;
        if (node.left.type === 'VariableDeclaration') {
          inner = blockScope([ node.left ], ctx, false);
          // each of an array's elements: one that is missing is not what the array's type says
          const id = node.left.declarations[0]?.id;
          if (node.type === 'ForOfStatement' && !node.await && node.left.kind !== 'var' && id?.type === 'Identifier') inner.scope.vars.set(id.name, eachOf(typeOf(node.right, ctx)));
          node.left = visit(node.left, inner);
        } else node.left = written(node.left, ctx);
        node.body = visit(node.body, inner);
        return node;
      }

      case 'CatchClause': {
        const scope = { vars: new Map(), parent: ctx.scope };
        for (const name of patternNames(node.param, [])) scope.vars.set(name, null);
        node.body = visit(node.body, { scope, self: ctx.self });
        return node;
      }

      case 'AssignmentExpression':
        node.left = written(node.left, ctx);
        node.right = visit(node.right, ctx);
        return node;

      case 'UpdateExpression':
        node.argument = written(node.argument, ctx);
        return node;

      case 'UnaryExpression':
        if (node.operator !== 'delete') break;
        node.argument = written(node.argument, ctx);
        return node;

      case 'ChainExpression':
        node.expression = spine(node.expression, ctx);
        return node;

      case 'TaggedTemplateExpression':
        node.tag = node.tag.type === 'MemberExpression' ? written(node.tag, ctx) : visit(node.tag, ctx);
        node.quasi = visit(node.quasi, ctx);
        return node;

      case 'CallExpression': case 'NewExpression': {
        const method = node.callee.type === 'MemberExpression';
        node.callee = method ? written(node.callee, ctx) : visit(node.callee, ctx);
        // `ribs.forEach(r => ...)`: each r is one of the array's elements (one that is missing is never handed over,
        // or is not what the array's type says: only what is read out of it is believed)
        const fn = node.arguments[0];
        let which = null, element = null;
        if (method && node.type === 'CallExpression' && !node.callee.computed && (fn?.type === 'ArrowFunctionExpression' || fn?.type === 'FunctionExpression')) {
          const t = typeOf(node.callee.object, ctx), name = node.callee.property.name;
          // (a Set's or a Map's forEach hands the value first)
          which = t?.record ? null : t?.element ? ELEMENT_CALLBACKS.get(name) : name === 'forEach' && (t?.of || t?.got) ? [ true ] : null;
          element = which ? valueOf(t.element ?? t.of ?? t.got) : null;
        }
        if (element) {
          node.arguments[0] = visitFunction(fn, ctx, fn.type === 'ArrowFunctionExpression' ? ctx.self : null, which.map(x => x ? element : null));
          for (let i = 1; i < node.arguments.length; i++) node.arguments[i] = visit(node.arguments[i], ctx);
        } else node.arguments = visit(node.arguments, ctx);
        if (method && node.type === 'CallExpression' && !node.optional) {
          const t = typeOf(node, ctx);
          if (t?.wrap) return as(node, t);
        }
        return node;
      }

      case 'MemberExpression': {
        written(node, ctx);
        // (by index only what a tuple says of that index: an array's element may be past its end)
        if (!node.optional && (!node.computed || tupleElement(typeOf(node.object, ctx), node.property))) {
          const t = typeOf(node, ctx);
          if (t?.wrap) return as(node, t);
        }
        return node;
      }
    }

    for (const key in node) if (key[0] !== '_' && !SKIP_KEYS.has(key)) node[key] = visit(node[key], ctx);
    return node;
  };

  // the names first
  const scan = (node, top) => {
    if (!node || typeof node !== 'object') return;
    if (Array.isArray(node)) {
      for (const x of node) scan(x, false);
      return;
    }
    if (node.type === 'TSTypeParameter') shadowed.add(node.name?.name ?? node.name);
    if (!top && NAMED_TYPES.has(node.type) && node.id?.name) shadowed.add(node.id.name);
    for (const key in node) if (key !== 'start' && key !== 'end' && key[0] !== '_') scan(node[key], false);
  };
  for (const x of program.body) {
    scan(exported(x), true);
    const source = typeof x.source?.value === 'string' ? x.source.value : null;
    if (x.type === 'ImportDeclaration') for (const y of x.specifiers) {
      declared.add(y.local.name);
      imports.set(y.local.name, { source, name: y.type === 'ImportSpecifier' ? nameOf(y.imported) : y.type === 'ImportDefaultSpecifier' ? 'default' : '*' });
    }
    if (x.type === 'ExportAllDeclaration' && !x.exported && source != null) stars.push(source);
    if (x.type === 'ExportNamedDeclaration') {
      for (const y of x.specifiers ?? []) exports.set(nameOf(y.exported), source != null ? { source, name: nameOf(y.local) } : { local: nameOf(y.local) });
      const d = x.declaration;
      if (d?.id?.name) exports.set(d.id.name, { local: d.id.name });
      if (d?.type === 'VariableDeclaration') for (const name of d.declarations.flatMap(y => patternNames(y.id, []))) exports.set(name, { local: name });
    }
    if (x.type === 'ExportDefaultDeclaration') {
      const local = x.declaration?.id?.name ?? (x.declaration?.type === 'Identifier' ? x.declaration.name : null);
      if (local != null) exports.set('default', { local });
    }
  }
  const stmts = program.body.map(exported);
  for (const name of [ ...lexicalNames(stmts, []), ...varNames(program.body, []), ...imports.keys() ]) {
    declared.add(name);
    values.add(name);
  }
  for (const x of stmts) {
    if ((NAMED_TYPES.has(x.type) || x.type === 'TSDeclareFunction') && x.id?.name) {
      declared.add(x.id.name);
      if (x.type !== 'TSInterfaceDeclaration' && x.type !== 'TSTypeAliasDeclaration') values.add(x.id.name);
    }
    if (x.type === 'ClassDeclaration') topClasses.add(x);
  }
  for (const x of stmts) {
    const name = x.id?.name;
    if (name == null || x.declare) continue;
    if (x.type === 'TSTypeAliasDeclaration') shapes.set(name, shapes.has(name) ? null : { alias: x.typeAnnotation });
    if (x.type !== 'TSInterfaceDeclaration' && x.type !== 'ClassDeclaration') continue;
    // an interface in several parts, or after the class of its name, is one shape; anything else of one name is none
    const had = shapes.get(name);
    if (shapes.has(name) && (!had || had.alias || x.type === 'ClassDeclaration')) {
      shapes.set(name, null);
      continue;
    }
    const s = had ?? (x.type === 'ClassDeclaration' ? classShape(x, true) : newShape());
    if (x.type === 'TSInterfaceDeclaration') {
      addSignatures(s, x.body.body);
      for (const h of x.extends ?? []) {
        if (h.expression?.type === 'Identifier') s.bases.push(h.expression.name);
          else s.open = true;
      }
    }
    shapes.set(name, s);
  }

  home.resolve = resolve;
  home.exported = exportedType;
  home.exportedValue = exportedValue;
  // a base by its name: a class's base is a class
  home.baseShape = (name, cls) => {
    const s = shadowed.has(name) ? null : named(name)?.shape;
    return s && (!cls || s.cls) ? s : null;
  };
  home.said = () => {
    const scope = top();
    for (let i = 0; i < program.body.length; i++) program.body[i] = visit(program.body[i], { scope, self: null });
  };
  return home;
};

// A type the module declares or imports under a builtin's name (an interface Map, a class Set) is not the builtin:
// its annotations are given a name the compiler takes for nothing
const ownTypeNames = program => {
  const own = new Set();
  const names = node => {
    if (!node || typeof node !== 'object') return;
    if (Array.isArray(node)) {
      for (const x of node) names(x);
      return;
    }
    if (node.type === 'TSTypeParameter') own.add(node.name?.name ?? node.name);
    if (NAMED_TYPES.has(node.type) && node.id?.name) own.add(node.id.name);
    if (node.type === 'ImportDeclaration') for (const y of node.specifiers) own.add(y.local.name);
    for (const key in node) if (key !== 'start' && key !== 'end' && key[0] !== '_') names(node[key]);
  };
  names(program.body);
  const taken = [ ...own ].filter(x => typeof x === 'string' && TYPES[x.toLowerCase()] != null);
  if (taken.length === 0) return;

  const rename = node => {
    if (!node || typeof node !== 'object') return;
    if (Array.isArray(node)) {
      for (const x of node) rename(x);
      return;
    }
    // (what was said of a read above is a builtin's, whatever the module calls its own)
    if (node._said) return rename(node.expression);
    if (node.type === 'TSTypeReference' && node.typeName?.type === 'Identifier' && taken.includes(node.typeName.name))
      node.typeName = { type: 'Identifier', start: node.typeName.start, end: node.typeName.end, name: node.typeName.name + ' of the module', _name: node.typeName.name };
    for (const key in node) if (key !== 'start' && key !== 'end' && key[0] !== '_') rename(node[key]);
  };
  rename(program.body);
};

// another module's types by the specifier the module being lowered imports it with (the linker's), or nothing
let typesOfModule = null;

const walk = node => {
  if (!node || typeof node !== 'object') return node;
  if (Array.isArray(node)) {
    for (const x of node) walk(x);
    return node;
  }

  switch (node.type) {
    case 'Program': {
      if (!globalThis.precompile && Prefs.optTypes) {
        if (Prefs.memberTypes !== false) moduleTypes(node, typesOfModule).said();
        ownTypeNames(node);
      }
      node.body = lowerList(node.body, true, null);
      // like tsc, imports only used as types or shadowed by a value declaration are elided
      const imports = node.body.filter(x => x.type === 'ImportDeclaration' && x.specifiers.length > 0);
      const used = new Set(), declared = new Set(lexicalNames(node.body, varNames(node.body, [])));
      qualify(node.body.filter(x => x.type !== 'ImportDeclaration'), new Set(imports.flatMap(x => x.specifiers.map(y => y.local.name))), x => used.add(x.name) && x);
      for (const x of imports) x.specifiers = x.specifiers.filter(y => used.has(y.local.name) && !declared.has(y.local.name));
      node.body = node.body.filter(x => !imports.includes(x) || x.specifiers.length > 0);
      return node;
    }

    case 'BlockStatement':
    case 'StaticBlock':
      node.body = lowerList(node.body, false, null);
      return node;

    case 'SwitchCase':
      walk(node.test);
      node.consequent = lowerList(node.consequent, false, null);
      return node;

    case 'ClassDeclaration':
    case 'ClassExpression':
      // type-only members
      node.body.body = node.body.body.filter(x => !x.type.startsWith('TS') && !x.declare);
      parameterProperties(node);
      break;
  }

  for (const key in node) if (!SKIP_KEYS.has(key)) walk(node[key]);
  return node;
};

export { moduleTypes };
export default (ast, typesOf = null) => {
  typesOfModule = typesOf;
  try {
    return walk(ast);
  } finally {
    typesOfModule = null;
  }
};
