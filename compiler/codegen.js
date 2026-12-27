import {
  K, T, FX, nKind, nType, nFx, isIrNode, N_A, N_B, N_C, N_D, resetIrCaches,
  Const, JvConst, DataRef, Local, BoundedLocal, Global, Assign,
  Bin, Un, Select, Convert, CONVERT_SIGNED, StrJoin, CONVERT_RANGE_KNOWN, CONVERT_CHECKED,
  Box, JvType, JvNum, JvPtr, JvBits, JvIsNum, Eq, Add, Cmp, JvTruthy, JvFalsy, JvNullish,
  Load, Store, MemCopy, MemFill,
  If, Loop, Break, Continue, BlockStmt, TypeSwitch, Return,
  Call, CallDynamic, Try, Throw, ThrowNew, Await, Yield,
  Alloc, GcBarrier, ArrGet, ArrPrefetch, ArrSet, ArrLenSet, LenGet, LenSet, RawC, FuncIdx, FuncRec
} from './ir.js';
import { BuiltinFuncs, BuiltinVars, InlineCalls, fullPrototypes } from './builtins.js';
import { TYPES, TYPE_FLAGS, TYPE_NAMES, TYPED_ARRAY_TYPES, ITERATOR_TYPES } from './types.js';
import { markRead, markStore, markStores, markElement, markTyped, shareReads, joined } from './rereads.js';
import taken, { takenFrom, classOf, kindOfList, slotsFor, givenOnce, surely, touches, touchesOfTarget, conflict } from './taken.js';
import semantic, { knownValue, unknownValue, storageInt, storageWide, storageBits, WIDE_BITS, numberMathName, typedArraySameTypeMethods } from './semantic.js';
import parse from './parse.js';
import { patternNames } from './modules.js';
import temporalPolyfillSource from './intl/temporal.js';
import intlPolyfillSource from './intl/intl.js';
import tzSource from './intl/tz.js';
import desugarUsing, { desugarTopLevelUsing } from './using.js';
import { sawUsing } from './parser/index.js';
import './prefs.js';

// jsval constants
const valNum = x => Const(T.jsval, x);
const VAL_UNDEFINED = JvConst(TYPES.undefined, 0);
const VAL_NULL = JvConst(TYPES.object, 0);
const VAL_TRUE = JvConst(TYPES.boolean, 1);
const VAL_FALSE = JvConst(TYPES.boolean, 0);
const valUndefined = () => VAL_UNDEFINED;
const valNull = () => VAL_NULL;
const valBool = b => b ? VAL_TRUE : VAL_FALSE;
const valOf = (payloadExpr, typeExpr) => Box(payloadExpr, typeof typeExpr === 'number' ? Const(T.i32, typeExpr) : typeExpr);
const valNumber = x => nType(x) === T.jsval ? x : Box(isWide(x) ? Convert(T.f64, x, CONVERT_SIGNED) : x, Const(T.i32, TYPES.number));
// a counter's i64 (semantic.js: storageWide); builtins keep their own raw i64s
const isWide = x => nType(x) === T.i64 && !globalThis.precompile;
const numValue = x => {
  const t = nType(x);
  return t === T.f64 ? x
    : t === T.i32 || isWide(x) ? Convert(T.f64, x, CONVERT_SIGNED)
    : t === T.u32 || t === T.ptr ? Convert(T.f64, x)
    : JvNum(x);
};
const isRawNum = x => { const t = nType(x); return t === T.f64 || t === T.i32 || t === T.u32 || t === T.ptr || isWide(x); };
const intLiteralValue = x => {
  const k = nKind(x);
  if (k === K.Const && (nType(x) === T.jsval || nType(x) === T.f64) && Number.isInteger(x[N_A])) return x[N_A];
  if (k === K.Box && x[N_B] && nKind(x[N_B]) === K.Const && x[N_B][N_A] === TYPES.number) return intLiteralValue(x[N_A]);
};
const isIntLiteral = x => intLiteralValue(x) !== undefined;
const isRawInt = x => { const t = nType(x); return t === T.i32 || t === T.u32 || t === T.i64 || t === T.u64 || t === T.ptr; };
// a literal fits a raw int type if representable at that width by EITHER signedness:
// wrapping +/-/* are bit-identical for i32/u32, so e.g. 3266489917 (> INT32_MAX) must stay
// raw i32 (Math.imul / >>> semantics), only genuinely-out-of-width values fall back to f64
const intLiteralFits = (type, value) =>
  type === T.i32 || type === T.u32 || type === T.ptr ? value >= -2147483648 && value <= 4294967295
  : type === T.i64 || type === T.u64 ? value >= -9007199254740991 && value <= 9007199254740991
  : false;
const rawIntType = (left, right) => {
  if (!isRawInt(left) && !isRawInt(right)) return null;
  if (!isRawInt(left) && !isIntLiteral(left)) return null;
  if (!isRawInt(right) && !isIntLiteral(right)) return null;
  const lt = nType(left), rt = nType(right);
  const type =
    lt === T.i64 || rt === T.i64 ? T.i64
    : lt === T.u64 || rt === T.u64 ? T.u64
    : lt === T.ptr || rt === T.ptr ? T.u32
    : lt === T.u32 || rt === T.u32 ? T.u32
    : T.i32;
  const leftLiteral = intLiteralValue(left);
  const rightLiteral = intLiteralValue(right);
  if (leftLiteral !== undefined && !intLiteralFits(type, leftLiteral)) return null;
  if (rightLiteral !== undefined && !intLiteralFits(type, rightLiteral)) return null;
  return type;
};
// whether two integers compare as words of that type: a signed and an unsigned one compare by value in a program
const comparesRaw = (type, ...sides) => type != null && (globalThis.precompile || type === T.i64 || sides.every(v => {
  const lit = intLiteralValue(v);
  return lit === undefined ? nType(v) === type || (type === T.u32 && nType(v) === T.ptr) : type === T.i32 ? lit <= 2147483647 : lit >= 0;
}));
const rawIntValue = (type, v) => nType(v) === type ? v
  : isIntLiteral(v) ? Const(type, intLiteralValue(v))
  : Convert(type, v, type === T.i32 || type === T.i64 ? CONVERT_SIGNED : 0);
const rawAddType = (left, right) => {
  const rawInt = rawIntType(left, right);
  if (rawInt != null) return nType(left) === T.ptr ? T.ptr : rawInt;
  if (!isRawNum(left) || !isRawNum(right)) return null;
  const lt = nType(left), rt = nType(right);
  if (lt === T.f64 || rt === T.f64) return T.f64;
  if (lt === T.ptr || lt === T.u32) return lt;
  if (rt === T.ptr || rt === T.u32) return rt;
  return T.i32;
};
const coerceValue = (v, type) => {
  const vt = nType(v);
  return type === T.jsval ? (vt === T.jsval ? v : valNumber(v))
    : vt === type ? v
    : type === T.ptr ? (isRawInt(v) ? Convert(T.ptr, v, 0) : JvPtr(v))
    : type === T.f64 ? numValue(v)
    : type === T.i64 && !globalThis.precompile ? (exactInt(numValue(v))?.[0] ?? Convert(T.i64, numValue(v), CONVERT_SIGNED | CONVERT_RANGE_KNOWN))
    : (type === T.i32 || type === T.u32) && isRawInt(v) ? Convert(type, v, type === T.i32 ? CONVERT_SIGNED : 0)
    : Convert(type, numValue(v), type === T.i32 ? CONVERT_SIGNED : 0);
};
const constBits = x => Math.max(1, Math.ceil(Math.log2(Math.abs(x) + 1)));
// a counter's own bound, where its node says it (lookup)
const wideBits = v => nKind(v) === K.Local && v[N_B] || WIDE_BITS;
// f64 arithmetic on integers that stays exact (< 2^53), done in i64: [ value, magnitude bits ]. Only where -0 and 0 are
// the same: comparisons, element indexes. An index may go past 2^53 in a product or in a sum with something under
// 2^48: rounded or not, that is still out of every array's range at the end
const exactInt = (d, index = false) => {
  if (globalThis.precompile) return null;
  if (nKind(d) === K.Const && nType(d) === T.f64 && Number.isInteger(d[N_A]) && Math.abs(d[N_A]) < 2 ** 52) return [ Const(T.i64, d[N_A] + 0), constBits(d[N_A]) ];
  if (nKind(d) === K.Convert && nType(d) === T.f64) {
    const v = d[N_B], t = nType(v);
    if (t === T.i64) return [ v, wideBits(v) ];
    if (t === T.i32 || t === T.u32 || t === T.ptr) return [ Convert(T.i64, v, t === T.i32 ? CONVERT_SIGNED : 0), 32 ];
    return null;
  }
  if (nKind(d) !== K.Bin || nType(d) !== T.f64) return null;
  const op = d[N_A];
  if (op !== '+' && op !== '-' && op !== '*' && op !== '%') return null;
  if (op === '%') index = false;
  const l = exactInt(d[N_B], index), r = l && exactInt(d[N_C], index);
  if (!r) return null;
  if (op === '%') return nKind(d[N_C]) === K.Const && d[N_C][N_A] !== 0 ? [ Bin('%', T.i64, l[0], r[0]), r[1] ] : null;
  const bits = op === '*' ? l[1] + r[1] : Math.max(l[1], r[1]) + 1;
  return bits <= 53 || (index && bits <= 62 && (op === '*' || Math.min(l[1], r[1]) <= 48)) ? [ Bin(op, T.i64, l[0], r[0]), bits ] : null;
};
const coerceReturnValue = (scope, v) => {
  if (scope.retType !== T.jsval) return coerceValue(v, scope.retType);
  if (nType(v) === T.jsval) {
    if (scope.returnType > 5) return Box(JvPtr(v), Const(T.i32, scope.returnType));
    return v;
  }
  if (scope.returnType != null && scope.returnType !== TYPES.number) return Box(v, Const(T.i32, scope.returnType));
  return valNumber(v);
};

const initBuilder = scope => {
  scope.body = [];
  scope.blockStack = [ scope.body ];
  scope.locals ??= Object.create(null);
  scope.tmpPool = Object.create(null);
  scope.tmpBusy = [];
  scope.tmpPinnedFloor = 0;
  scope.tmpCount = Object.create(null);
  scope.labelId ??= 0;
};

const curBlock = scope => scope.blockStack[scope.blockStack.length - 1];
const stmt = (scope, node) => { if (node != null) curBlock(scope).push(node); };

// whether IR (a node or list) can reach a collection: calls, allocations and type switches with deferred cases
const mayCollect = node => {
  if (!Array.isArray(node)) return false;
  if (isIrNode(node)) {
    if ((nFx(node) & FX.call) !== 0 || nKind(node) === K.TypeSwitch) return true;
    for (let i = 1; i < node.length; i++) if (mayCollect(node[i])) return true;
    return false;
  }
  for (let i = 0; i < node.length; i++) if (mayCollect(node[i])) return true;
  return false;
};
const CLASS_FIELD_INIT_MARKER = Symbol('class field init');

// evaluate for effects, discard value
const exprStmt = (scope, node) => {
  if (node == null) return;
  if (!isIrNode(node) && Array.isArray(node)) {
    for (let i = 0; i < node.length; i++) exprStmt(scope, node[i]);
    return;
  }
  if (nType(node) === T.none) { stmt(scope, node); return; }
  if ((nFx(node) & (FX.call | FX.writeMem | FX.writeLocal)) !== 0) stmt(scope, node);
};

const collect = (scope, fn) => {
  const list = [];
  const m = mark(scope);
  scope.blockStack.push(list);
  try { fn(); } finally { scope.blockStack.pop(); }
  release(scope, m);
  return list;
};

// scratch temp from the per-type pool, minted on first use
const tmp = (scope, type = T.jsval, init = null) => {
  const pool = scope.tmpPool[type] ??= [];
  let slot;
  // drop slots pinned while pooled
  do slot = pool.pop(); while (slot?.pinned);
  if (!slot) {
    const name = `#${type}${scope.tmpCount[type] = (scope.tmpCount[type] ?? 0) + 1}`;
    slot = scope.locals[name] = { type, temp: true, node: Local(name, type), pinned: false, deferred: false };
  }
  scope.tmpBusy.push(slot);
  if (init != null) stmt(scope, Assign(slot.node, init));
  return slot.node;
};

// release() returns temps taken since mark, only release where provably dead (reuse-while-live miscompiles)
const mark = scope => scope.tmpBusy.length;
const release = (scope, m) => {
  const busy = scope.tmpBusy;
  while (busy.length > m) {
    const slot = busy.pop();
    slot.pinned = false;
    scope.tmpPool[slot.type].push(slot);
  }
  if (m < scope.tmpPinnedFloor) scope.tmpPinnedFloor = m;
};

// named local that survives the whole function, never pooled
const local = (scope, name, type = T.jsval) => {
  const l = scope.locals[name];
  if (l) return Local(name, l.type);
  scope.locals[name] = { type };
  return Local(name, type);
};

// make expr safe to reference twice: consts/locals as-is, the rest into a temp
const reuse = (scope, expr) => {
  const k = nKind(expr);
  if (k === K.Const || k === K.Local || k === K.JvConst || k === K.Global || k === K.DataRef) return expr;
  if (k === K.Box &&
      (nKind(expr[N_A]) === K.Const || nKind(expr[N_A]) === K.DataRef) &&
      nKind(expr[N_B]) === K.Const) return expr;
  // an integer made a double (the result of `x | 0`, of a shift, of Math.imul): the integer is what is kept, so
  // that what takes it as an integer again (the next bitwise operator, Math.imul's ToUint32: exactUint32) reads it
  // back with no conversion and no range check, where a double temp hid what it held (a hash's rounds)
  if (k === K.Convert && nType(expr) === T.f64 && (nType(expr[N_B]) === T.i32 || nType(expr[N_B]) === T.u32) && !globalThis.precompile)
    return Convert(T.f64, reuse(scope, expr[N_B]), expr[N_C]);
  if (k === K.Box && !globalThis.precompile && nKind(expr[N_B]) === K.Const && expr[N_B][N_A] === TYPES.number && (nType(expr[N_A]) === T.i32 || (nKind(expr[N_A]) === K.Convert && nType(expr[N_A]) === T.f64))) {
    // `x | 0` of an integer is an i32 made from a u32: that one's sign
    if (nType(expr[N_A]) === T.i32) return valNumber(tmp(scope, T.i32, expr[N_A]));
    const from = nType(expr[N_A][N_B]);
    // copied even when a local: the caller may assign it before using this
    if (from === T.i32 || from === T.u32 || from === T.i64) {
      const copy = tmp(scope, from, expr[N_A][N_B]);
      return valNumber(Convert(T.f64, from === T.i64 ? BoundedLocal(copy[N_A], wideBits(expr[N_A][N_B])) : copy, expr[N_A][N_C]));
    }
  }
  // a known number is kept as its double, not boxed
  if (k === K.Box && nType(expr[N_A]) === T.f64 && !globalThis.precompile && nKind(expr[N_B]) === K.Const && expr[N_B][N_A] === TYPES.number) return valNumber(tmp(scope, T.f64, expr[N_A]));
  return tmp(scope, nType(expr), expr);
};
// a property key: an index worked out from integers stays one (as a key -0 is 0)
const reuseKey = (scope, expr) => {
  const int = isRawNum(expr) || (nKind(expr) === K.Box && nKind(expr[N_B]) === K.Const && expr[N_B][N_A] === TYPES.number) ? exactInt(numValue(expr), true) : null;
  return int && nKind(expr) !== K.Const ? valNumber(Convert(T.f64, tmp(scope, T.i64, int[0]), CONVERT_SIGNED)) : null;
};

const neverMinusZero = d => nKind(d) === K.Bin && nType(d) === T.f64 ? d[N_A] !== '*' && neverMinusZero(d[N_B]) && neverMinusZero(d[N_C]) : !Object.is(d[N_A], -0);

// reuse but always a named node (Local/Global): callers mint an AST Identifier from N_A
const reuseNamed = (scope, expr) => {
  const k = nKind(expr);
  if (k === K.Local || k === K.Global) return expr;
  return tmp(scope, nType(expr), expr);
};

const assign = (scope, target, value) => stmt(scope, Assign(target, value));

const emitIf = (scope, cond, thenFn, elseFn = null) => {
  let then, els = null;
  inferBranchStart(scope);
  // (a fast copy that can't be made throws out of here)
  try {
    then = collect(scope, thenFn);
    if (elseFn) { inferBranchElse(scope); els = collect(scope, elseFn); }
  } finally { inferBranchEnd(scope); }
  stmt(scope, If(cond, then, els));
};

// a BigInt dispatch: precompiled builtins only keep it for programs that use BigInts
const emitBigIntIf = (scope, cond, bigFn, otherFn) => {
  if (!globalThis.precompile) return emitIf(scope, cond, bigFn, otherFn);
  const dispatch = collect(scope, () => emitIf(scope, cond, bigFn, otherFn));
  stmt(scope, { __porfComptimeFlag: [ 'hasType', TYPES.bigint, dispatch, collect(scope, otherFn) ] });
};

const fresh = scope => `L${scope.labelId++}`;
// where a fast way goes when it gives up: render.js takes a jump there for unlikely
const freshRare = scope => fresh(scope) + 'x';
const identNode = name => typeof name === 'string' ? { type: 'Identifier', name } : name;
const memberNode = (object, property, computed = false, extra = null) => extra
  ? { type: 'MemberExpression', object, property, computed, ...extra }
  : { type: 'MemberExpression', object, property, computed };

// references through with statements check their objects first
const withReference = (scope, decl) => {
  const key = decl.type === 'Identifier' ? null : decl.type === 'AssignmentExpression' ? 'left' :
    decl.type === 'UpdateExpression' || decl.type === 'UnaryExpression' ? 'argument' : decl.type === 'CallExpression' ? 'callee' : null;
  const ident = key ? decl[key] : decl;
  if (ident.type !== 'Identifier' || !ident._withs) return null;

  const { _withs, ...plain } = ident;
  // with objects see the source name
  const name = ident.name.split('#')[0];
  // the innermost object having the name, resolved once
  let found = identNode('undefined');
  for (let i = _withs.length - 1; i >= 0; i--) found = {
    type: 'ConditionalExpression',
    test: { type: 'CallExpression', callee: identNode('__Porffor_with_has'), arguments: [ _withs[i], { type: 'Literal', value: name } ] },
    consequent: _withs[i],
    alternate: found
  };
  const obj = identNode(reuseNamed(scope, generate(scope, found))[N_A]);
  const test = { type: 'BinaryExpression', operator: '!==', left: obj, right: identNode('undefined') };
  const pick = (a, b) => ({ type: 'ConditionalExpression', test, consequent: a, alternate: b });
  const member = memberNode(obj, identNode(name));

  // a direct eval stays a plain call so its source can still be compiled
  if (decl.type === 'CallExpression' && name !== 'eval') return generate(scope, { ...decl, callee: pick(member, plain), _thisArg: obj });
  if (decl.type === 'AssignmentExpression' && decl.operator === '=') {
    const right = identNode(reuseNamed(scope, generate(scope, decl.right))[N_A]);
    return generate(scope, pick({ ...decl, left: member, right }, { ...decl, left: plain, right }));
  }
  return generate(scope, key ? pick({ ...decl, [key]: member }, { ...decl, [key]: plain }) : pick(member, plain));
};

const genStmt = (scope, node) => {
  const m = mark(scope);
  exprStmt(scope, generate(scope, node));
  release(scope, m);
};

// static data lives in its user's unit so each unit's text is self-contained
const unitOf = scope => scope.internal ? 'builtins' : scope.unit ?? 'main';
// render assigns the offsets
const dataSeg = (unit, key, bytes) => {
  // split into units, strings are one copy, builtins', for every unit: keys match by pointer, and a string's place is
  // the same whichever unit came to it first (render places builtins' data by its content)
  if (!modular) unit = 'main';
    else if (key?.startsWith('#str:')) unit = 'builtins';
  if (key != null) {
    const cached = dataCache.get(unit + '\0' + key);
    if (cached !== undefined) return cached;
  }
  const id = data.push(typeof bytes === 'function' ? bytes() : bytes) - 1;
  dataUnits[id] = unit;
  if (key != null) {
    dataCache.set(unit + '\0' + key, id);
    dataKeys[id] = key;
  }
  return id;
};
const dataRef = (unit, key, bytes) => DataRef(dataSeg(unit, key, bytes));
const zeroSeg = length => globalThis.precompile ? new Array(length).fill(0) : { zero: true, length };
// length then characters, two bytes each if wide
const stringRef = (scope, key, str, wide = false) => dataRef(unitOf(scope), key, () => {
  const len = str.length, size = 4 + (wide ? len * 2 : len);
  const bytes = globalThis.precompile ? new Array(size) : new Uint8Array(size);
  for (let i = 0; i < 4; i++) bytes[i] = (len >>> (i * 8)) & 0xff;
  for (let i = 0; i < len; i++) {
    const c = str.charCodeAt(i);
    if (wide) {
      bytes[4 + i * 2] = c & 0xff;
      bytes[5 + i * 2] = c >>> 8;
    } else bytes[4 + i] = c & 0xff;
  }
  return bytes;
});
let charStringsBytes;
// one character bytestrings are static
const charString = c => Bin('+', T.u32, dataRef('builtins', '#chars', charStringsBytes ??= Array.from({ length: 256 }, (_, i) => [ 1, 0, 0, 0, i, 0, 0, 0 ]).flat()), Bin('*', T.u32, c, Const(T.u32, 8)));

const isFuncType = type =>
  type === 'FunctionDeclaration' || type === 'FunctionExpression' || type === 'ArrowFunctionExpression' ||
  type === 'ClassDeclaration' || type === 'ClassExpression';
const hasFuncWithName = name =>
  name in funcIndex || name in builtinFuncs;

let doNotMarkFuncRef = false;

// an escaping coroutine func can be called dynamically: mark its generator/promise type
// used so prototype dispatch (.next/.then) is included, mirroring generateCall's direct path
const coroTypeUsed = func => {
  if (!func.generator && !func.async) return;
  usedTypes.add(func.async ? (func.generator ? TYPES.__porffor_asyncgenerator : TYPES.promise) : TYPES.__porffor_generator);
  if (func.async && func.generator) usedTypes.add(TYPES.promise);
};

const useFunctionValue = (func, markReferenced = true) => {
  if (markReferenced && !doNotMarkFuncRef) func.referenced = true;
  func.indirect = true;
  coroTypeUsed(func);
  // A method's body waits for the passes that generate what is referenced, after the program's classes are declared:
  // its calls of methods are made direct by name (devirtualCall), and generated as its class is declared it knew only
  // the methods before it (this.emit(...) of a method further down in the class stayed a dynamic call)
  if (markReferenced && func.referenced && func.ast?._method && !globalThis.precompile) return;
  if (markReferenced && !func.ast?._lateBody) func.generate?.();
};

// function value with no env: one static [fnIdx][0] record per func
const funcRef = (func, markReferenced = true) => {
  useFunctionValue(func, markReferenced);
  if (globalThis.precompile) return valOf(FuncRec(func.index), TYPES.function);
  return func._funcRefVal ??= valOf(FuncRec(func.index), TYPES.function);
};

const closureAwareFunc = func =>
  Prefs.closures &&
  !func.internal &&
  !func.noClosureEnv &&
  !func.topLevel &&
  !!(func.closureCaptures || func.closureCapturesThis || func.closurePassThrough);

const hasClosureOwnEnv = scope => closureLayout(scope).count > 0;

const hasClosureCaptures = func =>
  !!(func.closureCaptures || func.closureCapturesThis || func.closurePassThrough);

const directCallOnlyFunctionBinding = (scope, kind, name, node, func) =>
  (kind === 'const' || (kind === 'var' && (node._directCallMinStart ?? -1) > (node._declarator?.end ?? node.end ?? node.start ?? 0))) &&
  !func.selfAware &&
  // a direct call passes the caller's env, not the snapshot per-iteration captures need
  getClosureSnapshotCaptureNames(func).length === 0 &&
  (node._directCallRefs ?? 0) > 0 &&
  (node._valueRefs ?? 0) === 0 &&
  (node._writes ?? 0) === 0 &&
  !scope.closureOwnLocals?.[name];

const directCallOnlyRefs = node =>
  (node?._directCallRefs ?? 0) > 0 &&
  (node?._valueRefs ?? 0) === 0 &&
  (node?._writes ?? 0) === 0;

const nodeHasPerIterationCaptures = node => {
  const captures = node?._captures ?? {};
  for (const name in captures) if (captures[name].perIteration) return true;
  return false;
};

const directCallOnlyFunctionNode = node =>
  isFuncType(node?.type) &&
  !node._selfAware &&
  !node._usesArguments &&
  !nodeHasPerIterationCaptures(node) &&
  directCallOnlyRefs(node);

const closureBindingNeedsSlot = capture =>
  !directCallOnlyFunctionNode(capture?.node);

// own env layout: name -> 1-based slot
const closureLayout = scope => {
  if (scope.closureLayout) return scope.closureLayout;

  const slots = Object.create(null);
  let count = 0;
  for (const name in scope.closureOwnLocals ?? {}) {
    if (closureBindingNeedsSlot(scope.closureOwnLocals[name])) slots[name] = ++count;
  }
  if (scope.closureOwnThis) slots['#this'] = ++count;

  return scope.closureLayout = { slots, count };
};

const getPerIterationClosureCaptureNames = func => {
  if (!func) return [];
  if (func.perIterationClosureCaptureNames) return func.perIterationClosureCaptureNames;

  const out = [];
  for (const name in func.closureCaptures ?? {}) {
    if (func.closureCaptures[name]?.perIteration) out.push(name);
  }

  return func.perIterationClosureCaptureNames = out;
};

const getClosureSnapshotCaptureNames = func => {
  if (!func) return [];
  if (func.closureSnapshotCaptureNames) return func.closureSnapshotCaptureNames;

  const out = new Set(getPerIterationClosureCaptureNames(func));

  for (const name in func.closureCaptures ?? {}) {
    const capture = func.closureCaptures[name];
    const capturedFunc = capture?.node?._func;
    if (!capturedFunc) continue;

    for (const name of getPerIterationClosureCaptureNames(capturedFunc)) {
      out.add(name);
    }
  }

  return func.closureSnapshotCaptureNames = [ ...out ];
};

const closureOwnerMatches = (scope, owner) =>
  scope?.ast === owner ||
  scope?.ast?._closureSource === owner ||
  (
    owner?.type === 'Program' &&
    scope?.ast?.type === 'Program' &&
    scope.ast._variables === owner._variables
  );

const closureEnvNode = (scope, name, owner) => {
  let node = identNode(hasClosureOwnEnv(scope) ? '#closure_env_local' : '#closure_env');
  let slot;
  for (;; scope = scope.parentFunc) {
    if (closureOwnerMatches(scope, owner)) {
      if (name == null) return node;
      slot = closureLayout(scope).slots[name] ?? 0;
      break;
    }
    if (hasClosureOwnEnv(scope)) {
      node = memberNode(node, { type: 'Literal', value: 0 }, true, { _closureSlot: 0 });
    }
    // snapshots sit between a function's own env and its parent's
    const names = getClosureSnapshotCaptureNames(scope);
    slot = names.indexOf(name) + 1;
    if (slot) break;
    if (names.length) {
      node = memberNode(node, { type: 'Literal', value: 0 }, true, { _closureSlot: 0 });
    }
  }
  return memberNode(node, { type: 'Literal', value: slot }, true, {
    _closureSlot: slot,
    _skipChainDepth: true
  });
};
const closureLocalReadNode = (name, markReferenced = true) => ({
  type: 'Identifier',
  name,
  _skipClosureOwnLocals: true,
  _markFunctionReferenced: markReferenced
});

// mirror a binding into the scope's own closure env
const mirrorToClosureEnv = (scope, name, right = closureLocalReadNode(name)) =>
  genStmt(scope, { type: 'AssignmentExpression', operator: '=',
    left: closureEnvNode(scope, name, scope.ast), right });

const closureOwnLocalReadIsLocal = (scope, name) =>
  name in scope.locals &&
  !scope.closureOwnLocals?.[name]?.node?._writes;

const currentClosureEnv = scope => {
  if (hasClosureOwnEnv(scope)) {
    if (!scope.locals['#closure_env_local']) {
      throw new Error(`missing #closure_env_local in ${scope.name}`);
    }
    return Local('#closure_env_local', T.jsval);
  }
  if (scope.closureAware) return valOf(Local('#env', T.ptr), TYPES.__porffor_closureenv);
  return valUndefined();
};

// [parent u32][count u32][payload f64, type u8, padding x7]...
const makeClosureEnv = (scope, parent, count, values = null) => {
  const pointer = reuse(scope, Call('porf_env_new', [ JvPtr(parent), Const(T.u32, count) ], T.u32));
  if (values) {
    for (let i = 0; i < values.length; i++) {
      stmt(scope, Store('f64', pointer, 8 + i * 16, JvNum(values[i])));
      stmt(scope, Store('u8', pointer, 16 + i * 16, JvType(values[i])));
    }
  }
  // a fresh env stays young until something collects
  if (mayCollect(parent) || values?.some(mayCollect)) stmt(scope, GcBarrier(pointer, Const(T.i32, TYPES.__porffor_closureenv), 1));
  typeUsed(scope, TYPES.__porffor_closureenv);
  return valOf(pointer, TYPES.__porffor_closureenv);
};

// per-iteration captures get a snapshot env chained to the parent
const closureEnvFor = (scope, func) => {
  const env = currentClosureEnv(scope);
  const snap = getClosureSnapshotCaptureNames(func);
  if (snap.length === 0) return env;

  const parent = reuse(scope, env);
  const values = [];
  for (const name of snap) {
    values.push(reuse(scope, generate(scope, { type: 'Identifier', name, _closureFunc: func.closureCaptures?.[name]?.func })));
  }
  return reuse(scope, makeClosureEnv(scope, parent, values.length, values));
};

// closure value: heap [fnIdx][env] record
const makeClosureRecord = (scope, func, markReferenced = true) => {
  useFunctionValue(func, markReferenced);

  const env = closureEnvFor(scope, func);
  const fnIdx = globalThis.precompile ? FuncIdx(func.index) : (func._funcIdxNode ??= FuncIdx(func.index));
  return valOf(reuse(scope, Call('porf_fn_new', [ fnIdx, JvPtr(env) ], T.u32)), TYPES.function);
};

// builtins and top-level funcs only ever have one instance, so one static record
const staticFuncIdentity = func =>
  func.internal || !func.parentFunc || func.parentFunc.topLevel;

// non-capturing nested funcs still mint a fresh record per evaluation for identity
const makeFreshFuncRecord = (scope, func, markReferenced = true) => {
  useFunctionValue(func, markReferenced);
  const fnIdx = globalThis.precompile ? FuncIdx(func.index) : (func._funcIdxNode ??= FuncIdx(func.index));
  return valOf(reuse(scope, Call('porf_fn_new', [ fnIdx, Const(T.u32, 0) ], T.u32)), TYPES.function);
};

const makeFunctionValue = (scope, func, markReferenced = true) => {
  if (hasClosureCaptures(func)) return makeClosureRecord(scope, func, markReferenced);
  if (staticFuncIdentity(func)) return funcRef(func, markReferenced);
  return makeFreshFuncRecord(scope, func, markReferenced);
};

// a function expression is a new object each evaluation, never the static record
const materializeFunctionExpr = (scope, func, markReferenced = true) => {
  if (hasClosureCaptures(func)) return makeClosureRecord(scope, func, markReferenced);
  if (func.internal) return funcRef(func, markReferenced);
  return makeFreshFuncRecord(scope, func, markReferenced);
};

const materializeFunctionValue = (scope, func, markReferenced = true) => {
  if (staticFuncIdentity(func) && !hasClosureCaptures(func)) return funcRef(func, markReferenced);
  // per-iteration captures snapshot on every read, a cache can't tell iterations apart
  if (getPerIterationClosureCaptureNames(func).length > 0) return makeFunctionValue(scope, func, markReferenced);
  return cachedFunctionValue(scope, func, markReferenced);
};

// one record per activation: shared within it, fresh next call (cache resets to undefined)
const cachedFunctionValue = (scope, func, markReferenced = true) => {
  const cache = local(scope, `#func_cache_${unitStableId(func)}`, T.jsval);
  emitIf(scope, Bin('!=', T.i32, JvType(cache), Const(T.i32, TYPES.function)),
    () => assign(scope, cache, makeFunctionValue(scope, func, markReferenced)));
  return cache;
};

const generate = (scope, decl, name = undefined, valueUnused = false) => {
  if (valueUnused && !Prefs.optUnused) valueUnused = false;

  const withRef = withReference(scope, decl);
  if (withRef) return withRef;
  if (scope.inEval && completionResets.has(decl.type)) setCompletion(scope, valUndefined());

  switch (decl.type) {
    case 'BinaryExpression':
      return generateBinaryExp(scope, decl);

    case 'LogicalExpression':
      return generateLogicExp(scope, decl, valueUnused);

    case 'Identifier':
      return generateIdent(scope, decl);

    case 'FunctionDeclaration': {
      const [ func, out ] = generateFunc(scope, decl);
      if (decl._writes && !decl._skipVarUpdate) {
        // after the other hoisted functions, before later code that may use globals its body creates
        if (func.generate) (scope.hoistedGenerates ??= []).push(func);
        const name = decl.id.name, global = scope.topLevel;
        allocVar(scope, name, global);
        func.referenced = true;
        setLocalWithType(scope, name, global, materializeFunctionValue(scope, func, false), false, TYPES.function);
      }
      const capture = scope.closureOwnLocals?.[decl.id?.name];
      if (capture && closureBindingNeedsSlot(capture))
        mirrorToClosureEnv(scope, decl.id.name, closureLocalReadNode(decl.id.name, false));
      return out;
    }

    case 'ArrowFunctionExpression':
    case 'FunctionExpression':
      return generateFunc(scope, decl)[1];

    case 'BlockStatement':
      return generateBlock(scope, decl);

    case 'ReturnStatement':
      return generateReturn(scope, decl);

    case 'ExpressionStatement':
      return generateExp(scope, decl);

    case 'SequenceExpression':
      return generateSequence(scope, decl);

    case 'ChainExpression':
      return generateChain(scope, decl);

    case 'CallExpression':
    case 'NewExpression':
      return generateCall(scope, decl, valueUnused);

    case 'ThisExpression':
      return generateThis(scope, decl);

    case 'Super':
      return generateSuper(scope, decl);

    case 'Literal':
      return generateLiteral(scope, decl);

    case 'VariableDeclaration':
      return generateVar(scope, decl);

    case 'AssignmentExpression':
      return generateAssign(scope, decl, valueUnused);

    case 'UnaryExpression':
      return generateUnary(scope, decl);

    case 'UpdateExpression':
      return generateUpdate(scope, decl, valueUnused);

    case 'IfStatement':
      return generateIf(scope, decl);

    case 'ForStatement':
      return inLoop(scope, () => genNumberLoop(scope, decl, 'for') ?? genFloatLoop(scope, decl) ?? genLoop(scope, decl, 'for'), inductionOf(decl));

    case 'WhileStatement':
      return inLoop(scope, () => genNumberLoop(scope, decl, 'while') ?? genLoop(scope, decl, 'while'));

    case 'DoWhileStatement':
      return inLoop(scope, () => genNumberLoop(scope, decl, 'dowhile') ?? genLoop(scope, decl, 'dowhile'));

    case 'ForOfStatement':
      return inLoop(scope, () => generateForOf(scope, decl));

    case 'ForInStatement':
      return inLoop(scope, () => generateForIn(scope, decl));

    case 'SwitchStatement':
      return generateSwitch(scope, decl);

    case 'BreakStatement':
      return generateBreak(scope, decl);

    case 'ContinueStatement':
      return generateContinue(scope, decl);

    case 'LabeledStatement':
      return generateLabel(scope, decl);

    case 'EmptyStatement':
      return valUndefined();

    case 'MetaProperty':
      return generateMeta(scope, decl);

    case 'ConditionalExpression':
      return generateConditional(scope, decl);

    case 'ThrowStatement':
      return generateThrow(scope, decl);

    case 'TryStatement':
      return generateTry(scope, decl);

    case 'DebuggerStatement':
      return valUndefined();

    case 'ArrayExpression':
      return generateArray(scope, decl, name, globalThis.precompile);

    case 'ObjectExpression':
      return generateObject(scope, decl);

    case 'MemberExpression':
      return generateMember(scope, decl);

    case 'ClassExpression':
    case 'ClassDeclaration':
      return generateClass(scope, decl);

    case 'AwaitExpression':
      return generateAwait(scope, decl);

    case 'YieldExpression':
      return generateYield(scope, decl);

    case 'TemplateLiteral':
      return generateTemplate(scope, decl);

    case 'TaggedTemplateExpression':
      return generateTaggedTemplate(scope, decl);

    case 'ExportNamedDeclaration':
      if (!decl.declaration) {
        for (const spec of decl.specifiers ?? []) {
          const local = spec.local?.name;
          if (!local) continue;

          const func = resolveNamedFunction(scope, local);
          if (!func || func.internal) {
            return internalThrow(scope, 'Error', `porffor: unsupported export '${local}'`);
          }

          func.export = true;
          if (spec.exported?.name && spec.exported.name !== local) func.exportName = spec.exported.name;
          func.generate?.();
        }

        return valUndefined();
      }

      {
        const funcsBefore = new Set(funcs);
        generate(scope, decl.declaration);
        for (const x of funcs) {
          if (funcsBefore.has(x) || x.internal) continue;
          x.export = true;
          x.exportName ??= x.name;
          x.generate?.();
        }
      }

      return valUndefined();

    case 'TSAsExpression':
    case 'TSTypeAssertion': {
      const value = generate(scope, decl.expression);
      const type = extractTypeAnnotation(decl);
      if (type.irType) {
        if (nType(value) === type.irType) return value;
        if (type.irType === T.f64) return numValue(value);
        if (type.irType === T.ptr) return JvPtr(value);
        return Convert(type.irType, numValue(value), type.irType === T.i32 ? CONVERT_SIGNED : 0);
      }
      if (type.type === TYPES.bigint) return Box(numValue(value), Const(T.i32, TYPES.bigint));
      if (type.type != null && nType(value) !== T.jsval)
        return Box(type.type === TYPES.number ? numValue(value) : value, Const(T.i32, type.type));
      if (type.type > 5) return Box(JvPtr(value), Const(T.i32, type.type));
      return value;
    }

    case 'WithStatement':
      // declared, not assigned: strict (module) code has no implicit globals
      genStmt(scope, { type: 'VariableDeclaration', kind: 'let', declarations: [ { type: 'VariableDeclarator', id: decl._withWrite, init: { type: 'CallExpression', callee: identNode('__ecma262_ToObject'), arguments: [ decl.object ] } } ] });
      return generate(scope, decl.body);

    default:
      // ignore typescript nodes
      if (decl.type.startsWith('TS') ||
          decl.type === 'ImportDeclaration' && decl.importKind === 'type') {
        return valUndefined();
      }

      return internalThrow(scope, 'Error', `porffor: no generation for ${decl.type}`);
  }
};

const lookupName = (scope, name) => {
  if (name === undefined) return [ undefined, undefined ];
  if (name in scope.locals) return [ scope.locals[name], false ];
  if (name in globals) return [ globals[name], true ];

  return [ undefined, undefined ];
};

// a builtin global shadowed by a user binding (e.g. sta.js `function Test262Error() {}`)
// no longer refers to the builtin: name-based special-casing must not apply
const builtinShadowed = (scope, name) => {
  if (lookupName(scope, name)[0] != null || scope.closureCaptures?.[name] || scope.closureOwnLocals?.[name]) return true;
  const named = resolveNamedFunction(scope, name);
  return named != null && !named.internal;
};

// lightweight throw: a bare error-typed jsval carrying the message bytestring offset (ThrowNew)
const internalThrow = (scope, constructor, message) => {
  message = Prefs.d ? `${message} (in ${scope.name})` : message;
  const msg = message ? stringRef(scope, `#msg:${message}`, message) : Const(T.u32, 0);
  const errType = TYPES[constructor.toLowerCase()] ?? TYPES.error;
  typeUsed(scope, errType);
  stmt(scope, ThrowNew(errType, msg));
  return valUndefined();
};

// a function or class expression's own name, only bound inside it
const expressionNamed = func => func?.ast?.type === 'FunctionExpression' && !func.ast._porfDefaultName && !func.ast._varInit;

// unresolved: a source name with no binding in scope
const lookup = (scope, name, allowImplicitArguments = true, markFunctionReferenced = true, unresolved = false) => {
  if (globalThis.precompile && name === '_argc' && scope.usesArguments)
    return Box(Convert(T.f64, LenGet(JvPtr(Local('#allargs', T.jsval)))), Const(T.i32, TYPES.number));

  if (name in scope.locals) {
    const { type, metadata } = scope.locals[name], wide = type === T.i64 && !globalThis.precompile;
    const local = wide && metadata?.storageBits ? BoundedLocal(name, metadata.storageBits) : Local(name, type);
    return type === T.f64 || wide ? valNumber(local) : local;
  }

  // undefined/NaN/Infinity are values, not bindings
  if (name === 'undefined') return valUndefined();
  if (name === 'NaN') return valNum(NaN);
  if (name === 'Infinity') return valNum(Infinity);

  // implicit `arguments`: the #allargs param (render materialises all args, no raw argv access)
  if (allowImplicitArguments && scope.usesArguments && name === 'arguments' && !scope.arrow)
    return Local('#allargs', T.jsval);

  // self-reference reads the function's own value (#callee), preserving identity
  if (scope.selfAware && name === scope.name && !scope.ast._reassigned) return Local('#callee', T.jsval);

  // a function's own var shadows globals and outer functions of its name
  const ownVar = !scope.topLevel && scope.hoists?.get(name) === HOIST_DECL && !scope.namedFuncBindings?.[name];

  // a function declared in an enclosing function shadows a global of the same name
  if (name in globals && !ownVar && !hasScopedNamedFunction(scope, name)) {
    const global = Global(name, globals[name].type ?? T.jsval);
    return (globals[name].type ?? T.jsval) === T.f64 ? valNumber(global) : global;
  }

  const hoisted = (!(name in funcIndex) || ownVar) && lookupHoistedVar(scope, name);
  if (hoisted) return hoisted;

  // Porffor.TYPES.x folds to its id
  if (name.startsWith('__Porffor_TYPES_')) return Const(T.i32, TYPES[name.slice(16)]);

  // %TypedArray% is not a global
  if (name === 'TypedArray' && !globalThis.precompile) return null;

  // a declared function shadows a builtin (function String() {}), included builtins with getters still use them
  const namedFunc = resolveNamedFunction(scope, name);
  if (namedFunc && !(namedFunc.internal && ('#get_' + name) in builtinFuncs) && !(unresolved && expressionNamed(namedFunc))) return materializeFunctionValue(scope, namedFunc, markFunctionReferenced);

  // builtin value globals like Number.MAX_VALUE
  if (name in builtinVars) {
    // a well-known symbol can be used as a key on anything (eg Object.getOwnPropertyDescriptor)
    if (name.startsWith('__Symbol_') && !globalThis.precompile) {
      memberDemands.add(name.slice(2));
      iteratorDemands.add(name.slice(2));
    }

    const v = builtinVars[name];
    return typeof v === 'function' ? v(scope, irBuiltinHelpers(scope, name, {})) : v;
  }

  if (name in builtinFuncs && !(name in funcIndex)) includeBuiltin(scope, name);
  const globalFunc = globalFuncByName(scope, name);
  if (globalFunc && !(unresolved && expressionNamed(globalFunc))) return materializeFunctionValue(scope, globalFunc);

  // missing member of an existing namespace reads as undefined
  if (name.startsWith('__')) {
    if ((name + '$get') in builtinFuncs) {
      // X.prototype.accessor reads with the prototype as receiver
      if (name.includes('_prototype_')) return generate(scope, {
        type: 'CallExpression',
        callee: { type: 'Identifier', name: name + '$get' },
        arguments: [],
        _thisArg: { type: 'Identifier', name: name.slice(0, name.indexOf('_prototype_') + 10) }
      });
      const owner = name.slice(2, name.indexOf('_', 2));
      if (owner in builtinFuncs) return generate(scope, {
        type: 'CallExpression',
        callee: { type: 'Identifier', name: name + '$get' },
        arguments: [],
        _thisArg: { type: 'Identifier', name: owner }
      });
      return internalThrow(scope, 'TypeError', 'Accessor called without object');
    }
    let parent = name.slice(2).split('_').slice(0, -1).join('_');
    if (parent.includes('_')) parent = '__' + parent;
    if (lookup(scope, parent) != null) return valUndefined();
  }

  // the func referencing itself under another name, the static record keeps identity
  if (scope.name === name) return materializeFunctionValue(scope, funcByIndex(scope.index));

  return null;
};

// closures read top-level lexicals through an initialized flag
const tdzFlag = (scope, name) => Global(allocVar(scope, '#init_' + name, true, T.i32), T.i32);
const tdzCheck = (scope, name) => emitIf(scope, Bin('==', T.i32, tdzFlag(scope, name), Const(T.i32, 0)),
  () => internalThrow(scope, 'ReferenceError', `Cannot access '${unhackName(name)}' before initialization`));
const tdzInit = (scope, name) => assign(scope, tdzFlag(scope, name), Const(T.i32, 1));

// the number a const binding was given as a literal: read as that number
const constNumber = decl => {
  const v = decl._resolvedVariable, d = v?.node?._declarator;
  if (v?.kind !== 'const' || globalThis.precompile || process.env.PORF_NO_CONST_NUMBERS || d?.id !== v.node || !d.init) return null;
  const neg = d.init.type === 'UnaryExpression' && d.init.operator === '-', lit = neg ? d.init.argument : d.init;
  return lit.type === 'Literal' && typeof lit.value === 'number' ? (neg ? -lit.value : lit.value) : null;
};

const generateIdent = (scope, decl) => {
  // TDZ: read before its let/const initializer (static flag from binding resolver)
  if (decl._tdz) return internalThrow(scope, 'ReferenceError', `Cannot access '${unhackName(decl.name)}' before initialization`);
  if (decl._tdzCheck) tdzCheck(scope, decl.name);
  const number = constNumber(decl);
  if (number !== null) return valNum(number);

  if (decl.name === '#closure_env') {
    if (!scope.closureAware) throw new Error(`missing closure env in ${scope.name}`);
    return currentClosureEnv(scope);
  }

  let closureOwner = null;
  if (decl._closureFunc && !(decl.name in scope.locals)) closureOwner = decl._closureFunc;
  else if (!decl._skipClosureOwnLocals && scope.closureOwnLocals?.[decl.name] && !closureOwnLocalReadIsLocal(scope, decl.name)) closureOwner = scope.ast;
  if (closureOwner) {
    const func = decl._resolvedVariable?.node?._porfforFunc ?? resolveNamedFunction(scope, decl.name);
    if (func) useFunctionValue(func, decl._markFunctionReferenced !== false);
    return sealAppended(decl, generate(scope, closureEnvNode(scope, decl.name, closureOwner)));
  }

  // JSON.parse called indirectly may get a reviver
  if (decl.name === '__JSON_parse' && !globalThis.precompile) includeBuiltin(scope, '__Porffor_json_reviverUsed');
  if (decl._builtinMember && decl.name in builtinFuncs) return materializeFunctionValue(scope, builtinShadow(decl.name) ?? includeBuiltin(scope, decl.name));

  const boundFunc = decl._resolvedVariable?.node?._porfforFunc;
  if (boundFunc && !decl._selfBinding && decl._resolvedVariable.scope.type !== 'Program' && !decl._resolvedVariable.node._writes && !decl._resolvedVariable.node._boxed) return materializeFunctionValue(scope, boundFunc);

  if (scope._feedbackFast) {
    const shadow = scope._feedbackPlan.get(decl._resolvedVariable?.node);
    if (shadow) return local(scope, shadow.shadow, T.f64);
  }
  if (decl.name in scope.locals) (scope.locals[decl.name].metadata ??= {}).read = true;
  const out = lookup(scope, decl.name, !(decl.name === 'arguments' && decl._resolvedBinding), decl._markFunctionReferenced !== false,
    decl.start != null && !decl._resolvedBinding && !globalThis.precompile);
  if (out) return sealAppended(decl, out);

  // a variable of a module whose unit comes later
  if (moduleVars.has(decl.name)) return Global(allocVar(scope, decl.name, true), T.jsval);

  // unresolvable names can still be global object properties
  if (globalObjectUsed) return globalGet(scope, decl.name);
  return internalThrow(scope, 'ReferenceError', `${unhackName(decl.name)} is not defined`);
};

const generateYield = (scope, decl) => {
  let arg = decl.argument ?? DEFAULT_VALUE;

  if (decl.delegate) {
    const gen = !scope.async && knownType(scope, getNodeType(scope, arg)) === TYPES.__porffor_generator ? reuse(scope, generate(scope, arg)) : null;
    const rec = gen ? null : reuse(scope, builtinCall(scope, scope.async ? '__Porffor_iterator_getAsync' : '__Porffor_iterator_get', [ generate(scope, arg) ]));
    const received = tmp(scope, T.jsval, valUndefined());
    const mode = tmp(scope, T.i32, Const(T.i32, 0));
    const value = tmp(scope, T.jsval);
    const L = fresh(scope);
    stmt(scope, Loop(null, null, collect(scope, () => {
      let done;
      if (gen) {
        done = reuse(scope, Call('__Porffor_coroutine_resume', [ gen, received, mode ], T.i32));
        stmt(scope, Call('__Porffor_coroutine_setRaw', [ Call('__Porffor_coroutine_raw', [ gen ], T.i32) ], T.none));
        assign(scope, value, Call('__Porffor_coroutine_value', [ gen ]));
      } else {
        assign(scope, value, scope.async
          ? builtinCall(scope, '__Porffor_iterator_complete', [ rec, awaitValue(scope, builtinCall(scope, '__Porffor_iterator_call', [ rec, received, mode ])) ])
          : builtinCall(scope, '__Porffor_iterator_resume', [ rec, received, mode ]));
        done = iteratorDone(rec);

        // sync iterator values are awaited as by CreateAsyncFromSyncIterator, rejections close it unless done
        if (scope.async) emitIf(scope, Bin('!=', T.i32, Convert(T.i32, JvNum(ArrGet(JvPtr(rec), Const(T.i32, 3)))), Const(T.i32, 2)), () => {
          const tmpName = '#catch_tmp' + (scope.catchId = (scope.catchId ?? 0) + 1);
          allocVar(scope, tmpName);
          const caught = Local(tmpName, T.jsval);
          scope.hasTry = true;
          stmt(scope, Try(collect(scope, () => assign(scope, value, awaitValue(scope, value))), tmpName, collect(scope, () => {
            emitIf(scope, Bin('==', T.jsval, caught, JvConst(TYPES.__porffor_generator, 0)), () => stmt(scope, Throw(caught)));
            emitIf(scope, Un('!', T.i32, iteratorDone(rec)), () => exprStmt(scope, builtinCall(scope, '__Porffor_iterator_close', [ rec ])));
            stmt(scope, Throw(caught));
          })));
        });
      }

      emitIf(scope, done, () => {
        emitIf(scope, Bin('==', T.i32, mode, Const(T.i32, 2)), () => generateReturn(scope, { type: 'ReturnStatement', argument: identNode(value[N_A]) }));
        stmt(scope, Break(L));
      });
      assign(scope, received, Yield(value, 1));
      assign(scope, mode, Call('porf_yield_mode', [], T.i32));
    }), L));
    return value;
  }

  // AsyncGeneratorYield(? Await(value))
  if (scope.async) arg = { type: 'AwaitExpression', argument: arg };
  return Yield(coerceValue(generate(scope, arg), T.jsval));
};

// inlined so plain classes don't pull in the object machinery
const jvIsObject = (v, t) => Bin('&&', T.i32,
  Bin('&&', T.i32,
    Bin('>', T.i32, t, Const(T.i32, TYPES.symbol)),
    Bin('||', T.i32, Bin('!=', T.i32, JvPtr(v), Const(T.i32, 0)), Bin('!=', T.i32, t, Const(T.i32, TYPES.object)))),
  Bin('&&', T.i32,
    Bin('!=', T.i32, t, Const(T.i32, TYPES.string)),
    Bin('!=', T.i32, t, Const(T.i32, TYPES.bytestring))));

const generateReturn = (scope, decl) => {
  let arg = decl.argument ?? DEFAULT_VALUE;
  if (scope.async && scope.generator && decl.argument) arg = { type: 'AwaitExpression', argument: arg };

  // inside try/catch with a finally: park the value and let the finalizer complete the return
  const fin = scope.finallyStack?.[scope.finallyStack.length - 1];
  if (fin) {
    if (scope.retType === T.none) {
      if (arg.type !== 'Identifier') exprStmt(scope, generate(scope, arg));
    } else {
      assign(scope, Local(fin.val, T.jsval), coerceValue(generate(scope, arg), T.jsval));
    }
    finallyExit(scope, fin, FIN_RETURN);
    return;
  }

  // void IR retType (distinct from porffor returnType): evaluate arg for effects only
  if (scope.retType === T.none) {
    if (arg.type !== 'Identifier') exprStmt(scope, generate(scope, arg));
    stmt(scope, Return());
    return;
  }

  // builtin constructors take their prototype from new.target
  if (scope.constr && globalThis.precompile && scope.retType === T.jsval && staticFuncIdentity(scope) && !hasClosureCaptures(scope)) {
    const ret = reuse(scope, coerceReturnValue(scope, generate(scope, arg)));
    const newTarget = Local('#newtarget', T.jsval);
    emitIf(scope, Bin('&&', T.i32, JvTruthy(newTarget), Bin('!=', T.i32, JvPtr(newTarget), JvPtr(funcRef(scope, false)))),
      () => exprStmt(scope, builtinCall(scope, '__Porffor_object_setPrototypeFromConstructor', [ ret, newTarget ])));
    stmt(scope, Return(ret));
    return;
  }

  // constructors coerce their return value
  if (scope.constr && !globalThis.precompile) {
    const constructing = () => Bin('!=', T.i32, JvType(Local('#newtarget', T.jsval)), Const(T.i32, TYPES.undefined));
    const thisVal = () => scope.ast._thisBinding ? derivedThis(scope, identNode(scope.ast._thisBinding.name)) : Local('#this', T.jsval);
    const retThis = () => stmt(scope, Return(thisVal()));

    // return undefined / return this give back the new instance when constructing
    if ((arg.type === 'Identifier' && arg.name === 'undefined') || arg.type === 'ThisExpression') {
      if (scope._onlyConstr) return void retThis();
      emitIf(scope, constructing(), retThis, () => stmt(scope, Return(generate(scope, arg))));
      return;
    }

    const ret = reuse(scope, generate(scope, arg));
    const returnRet = () => stmt(scope, Return(coerceReturnValue(scope, ret)));
    if (nType(ret) !== T.jsval) {
      const primitiveReturn = () => {
        if (scope.subclass) internalThrow(scope, 'TypeError', 'Subclass can only return an object or undefined');
        else retThis();
      };
      if (scope._onlyConstr) primitiveReturn();
      else emitIf(scope, constructing(), primitiveReturn);
      returnRet();
      return;
    }

    const checks = () => {
      // non-object return -> the new instance
      if (!scope.subclass) return stmt(scope, Return(Call('porf_ctor_ret', [ ret, thisVal() ])));
      // undefined from a subclass gives back the new instance
      emitIf(scope, Bin('==', T.i32, JvType(ret), Const(T.i32, TYPES.undefined)), retThis);
      emitIf(scope, Un('!', T.i32, jvIsObject(ret, reuse(scope, JvType(ret)))),
        () => internalThrow(scope, 'TypeError', 'Subclass can only return an object or undefined'));
    };
    if (scope._onlyConstr) checks();
    else emitIf(scope, constructing(), checks);
    returnRet();
    return;
  }

  stmt(scope, Return(coerceReturnValue(scope, generate(scope, arg))));
};

// a + b: both known primitive strings -> direct strcat, else the coercing concatStrings builtin
const knownStr = ty => ty === TYPES.string || ty === TYPES.bytestring;
// x += y on an append target (see porf_str_append): strings may extend x in place, else a normal +
// numbers append their ToString, out of line so number adds stay inline
const appendOp = (scope, left, right, leftType, rightType) => {
  const numRight = rightType === TYPES.number || (nType(right) !== T.jsval && isRawNum(right));
  if (nType(left) !== T.jsval || leftType === TYPES.number || (nType(right) !== T.jsval && !numRight)) return performOp(scope, '+', left, right, leftType, rightType);
  const l = reuse(scope, left), r = reuse(scope, coerceValue(right, T.jsval));
  if (knownStr(leftType) && knownStr(rightType)) return Call('porf_str_append', [ l, r ]);
  if (knownStr(leftType) && numRight) return Call('porf_str_append', [ l, builtinCall(scope, '__ecma262_ToString', [ r ]) ]);
  if (leftType != null && !knownStr(leftType)) return performOp(scope, '+', l, r, leftType, rightType);
  const sum = () => Box(Bin('+', T.f64, JvNum(l), JvNum(r)), Const(T.i32, TYPES.number));
  if (numRight) return Select(Bin('&&', T.i32, JvIsNum(l), JvIsNum(r)), sum(), builtinCall(scope, '__Porffor_numappend', [ l, r ]));
  if (rightType != null && !knownStr(rightType)) return performOp(scope, '+', l, r, leftType, rightType);

  const isStrVal = x => Bin('==', T.i32, Bin('|', T.i32, JvType(x), Const(T.i32, 0b10000000)), Const(T.i32, TYPES.bytestring));
  const out = tmp(scope, T.jsval);
  // sums before strings: two tests more in a call that copies characters
  emitIf(scope, Bin('&&', T.i32, JvIsNum(l), JvIsNum(r)), () => assign(scope, out, sum()), () => {
    const bothStr = tmp(scope, T.i32, Const(T.i32, 0));
    emitIf(scope, isStrVal(l), () => assign(scope, bothStr, isStrVal(r)));
    emitIf(scope, bothStr,
      () => assign(scope, out, Call('porf_str_append', [ l, r ])),
      () => assign(scope, out, builtinCall(scope, '__Porffor_numappend', [ l, r ])));
  });
  return out;
};
// obj[key] += y: strings may become or extend ropes (see porf_rope_add)
const ropeMemberAppend = (scope, obj, key, hash, right, strict, set) => {
  const keyHash = hash != null ? Const(T.i32, hash) : reuse(scope, builtinCall(scope, '__Porffor_object_hash', [ key ], T.i32));
  let cur;
  if (hash != null && Prefs.ic && !runsOnce(scope) && !globalThis.precompile && !process.env.PORF_NO_APPEND_IC) {
    // a shaped object's data slot read inline, as any read's (ropes are only ever in dictionaries); else getAppend
    const site = icSite(scope, 16);
    const o = reuse(scope, coerceValue(obj, T.jsval));
    obj = o;
    const [ value, type, hit, ptr, shape ] = icHit(scope, o, site.fast);
    const values = Load('u32', ptr, 12);
    const hit2 = Bin('==', T.u32, Load('u32', site.fast, 8), shape);
    cur = reuse(scope, Select(hit, Box(Load('f64', value, 0), Load('u8', type, 0)),
      Select(hit2, Box(Load('f64', Bin('+', T.u32, values, Load('u16', site.fast, 12)), 0), Load('u8', Bin('+', T.u32, values, Load('u16', site.fast, 14)), 0)),
        builtinCall(scope, '__Porffor_object_getAppend', [ o, key, keyHash, site.slot ]))));
  } else {
    const ic = hash != null && Prefs.ic && !runsOnce(scope) ? icSlot(scope) : Const(T.i32, 0);
    cur = reuse(scope, builtinCall(scope, '__Porffor_object_getAppend', [ obj, key, keyHash, ic ]));
  }
  const r = reuse(scope, coerceValue(generate(scope, right), T.jsval));
  return ropeMemberStore(scope, obj, key, keyHash, cur, r, getNodeType(scope, right), strict, set);
};
const ropeMemberStore = (scope, obj, key, keyHash, cur, r, rightType, strict, set) => {
  const t = JvType(cur);
  const value = tmp(scope, T.jsval);
  emitIf(scope, Bin('||', T.i32, Bin('==', T.i32, Bin('|', T.i32, t, Const(T.i32, 0b10000000)), Const(T.i32, TYPES.bytestring)), Bin('==', T.i32, t, Const(T.i32, TYPES.__porffor_rope))),
    () => assign(scope, value, builtinCall(scope, '__Porffor_rope_add', [ cur, r ])),
    () => assign(scope, value, coerceValue(performOp(scope, '+', cur, r, null, rightType), T.jsval)));
  const out = tmp(scope, T.jsval);
  emitIf(scope, Bin('==', T.i32, JvType(value), Const(T.i32, TYPES.__porffor_rope)),
    () => assign(scope, out, builtinCall(scope, '__Porffor_object_setAppend', [ obj, key, keyHash, value, Const(T.i32, strict ? 1 : 0) ])),
    () => assign(scope, out, coerceValue(set(value), T.jsval)));
  return out;
};

// reads of an append target seal it: the string may be held elsewhere from then on
const sealAppended = (decl, value) => {
  if (!decl._resolvedVariable?.node._appended || decl._lengthRead || nType(value) !== T.jsval) return value;
  // statically typed non-strings (eg f64 locals) are never builders
  const t = JvType(value);
  if (nKind(t) === K.Const && t[N_A] !== TYPES.string && t[N_A] !== TYPES.bytestring) return value;
  return Call('porf_str_seal', [ value ]);
};

const concatStrings = (scope, left, right, leftType, rightType) =>
  builtinCall(scope, knownStr(leftType) && knownStr(rightType) ? '__Porffor_strcat' : '__Porffor_concatStrings', [ reuse(scope, left), reuse(scope, right) ]);

// truthiness as i32. JvTruthy is the shared runtime helper, statically-known
// types collapse to the cheap path. `type` = inferred porffor type (TYPES|null)
const truthy = (scope, node, type = null) => {
  const t = nType(node);
  if (t === T.f64) {
    const d = reuse(scope, node);
    return Bin('&', T.i32, Bin('!=', T.f64, d, Const(T.f64, 0)), Bin('==', T.f64, d, d));
  }
  if (t === T.i32 || t === T.u32 || t === T.ptr) return Bin('!=', t, node, Const(t, 0));

  if (type === TYPES.number) {
    const d = reuse(scope, numValue(node));
    return Bin('&', T.i32, Bin('!=', T.f64, d, Const(T.f64, 0)), Bin('==', T.f64, d, d));
  }
  if (type === TYPES.string || type === TYPES.bytestring)
    return Bin('!=', T.i32, LenGet(JvPtr(node)), Const(T.i32, 0));
  if (type === TYPES.undefined) return Const(T.i32, 0);
  // booleans are 0/1, only null objects are falsy
  if (type === TYPES.boolean) return nKind(node) === K.Box || nKind(node) === K.JvConst ? JvTruthy(node) : Bin('!=', T.f64, JvNum(node), Const(T.f64, 0));
  if (type === TYPES.object) return Bin('!=', T.u32, JvPtr(node), Const(T.u32, 0));

  return JvTruthy(node);
};

// a test's truth as i32, && || ! short-circuit without making values
const condOf = (scope, node) => {
  if (node.type === 'LogicalExpression' && (node.operator === '&&' || node.operator === '||')) {
    const c = tmp(scope, T.i32, condOf(scope, node.left));
    emitIf(scope, node.operator === '&&' ? c : Un('!', T.i32, c), () => assign(scope, c, condOf(scope, node.right)));
    return c;
  }
  if (node.type === 'UnaryExpression' && node.operator === '!') return Un('!', T.i32, condOf(scope, node.argument));
  // new.target is undefined or a constructor
  if (node.type === 'MetaProperty' && node.meta.name === 'new') return Bin('!=', T.i32, JvType(coerceValue(generate(scope, node), T.jsval)), Const(T.i32, TYPES.undefined));
  return truthy(scope, generate(scope, mayLack(node)), getNodeType(scope, node));
};

const falsy = (scope, node, type = null) => {
  const t = nType(node);
  if (t === T.f64 || t === T.i32 || t === T.u32 || t === T.ptr || type === TYPES.number || type === TYPES.string || type === TYPES.bytestring || type === TYPES.undefined)
    return Un('!', T.i32, truthy(scope, node, type));

  return JvFalsy(node);
};

// 1 if null/undefined: both are singletons with fixed bit patterns, so a plain bit compare
const nullish = (scope, node, type = null) => {
  if (type === TYPES.undefined) return Const(T.i32, 1);
  if (type === TYPES.object) return Bin('==', T.jsval, node, valNull());
  if (type != null) return Const(T.i32, 0);
  return JvNullish(node);
};

// exact f64 integer arithmetic (< 2^53) wraps the same in u32: [ u32 value, magnitude bits ]
const exactUint32 = d => {
  if (nKind(d) === K.Convert && (nType(d[N_B]) === T.i32 || nType(d[N_B]) === T.u32)) {
    // a u32 load has an i32 type but stays unsigned in c
    const v = nKind(d[N_B]) === K.Load && d[N_B][N_A] === 'u32' ? Load('i32', d[N_B][N_B], d[N_B][N_C], d[N_B][N_D]) : d[N_B];
    return [ Convert(T.u32, v, 0), 32 ];
  }
  if (nKind(d) === K.Convert && isWide(d[N_B])) return [ Convert(T.u32, d[N_B], 0), wideBits(d[N_B]) ];
  if (nKind(d) === K.Const && nType(d) === T.f64 && Number.isInteger(d[N_A]) && Math.abs(d[N_A]) < 2 ** 32) return [ Const(T.u32, d[N_A] >>> 0), Math.max(1, Math.ceil(Math.log2(Math.abs(d[N_A]) + 1))) ];
  if (nKind(d) !== K.Bin || nType(d) !== T.f64 || (d[N_A] !== '+' && d[N_A] !== '-' && d[N_A] !== '*')) return null;
  const l = exactUint32(d[N_B]), r = l && exactUint32(d[N_C]);
  if (!r) return null;
  const bits = d[N_A] === '*' ? l[1] + r[1] : Math.max(l[1], r[1]) + 1;
  return bits <= 53 ? [ Bin(d[N_A], T.u32, l[0], r[0]), bits ] : null;
};
const toUint32 = (scope, d) => {
  const exact = exactUint32(d);
  if (exact) return exact[0];
  // ints divided by a constant, truncated: the double quotient cannot round up to the next integer in this range
  if (nKind(d) === K.Bin && d[N_A] === '/' && nKind(d[N_C]) === K.Const && d[N_C][N_A] > 0) {
    const l = exactInt(d[N_B]), r = l && exactInt(d[N_C]);
    if (r && l[1] + r[1] <= 52) return Convert(T.u32, Bin('/', T.i64, l[0], r[0]), 0);
  }
  if (nKind(d) === K.Bin && d[N_A] === '%') {
    const int = exactInt(d);
    if (int) return Convert(T.u32, int[0], 0);
  }
  return Un('touint32', T.u32, d);
};

// bitwise on f64s: ToUint32 both, run it as i32, mask shifts, back to f64
const bitwiseOp = (scope, op, l, r) => {
  const li = toUint32(scope, l), ri = toUint32(scope, r);
  if (op === '>>>')
    return Convert(T.f64, Bin('>>', T.u32, li, Bin('&', T.u32, ri, Const(T.u32, 31))), 0);
  const a = Convert(T.i32, li, CONVERT_RANGE_KNOWN | CONVERT_SIGNED);
  const b = Convert(T.i32, ri, CONVERT_RANGE_KNOWN | CONVERT_SIGNED);
  const shift = op === '<<' || op === '>>';
  return Convert(T.f64, Bin(op, T.i32, a, shift ? Bin('&', T.i32, b, Const(T.i32, 31)) : b), CONVERT_SIGNED);
};

// f64 op f64 for everything but +
const numericOp = (scope, op, l, r) => {
  switch (op) {
    case '-': case '*': case '/': return Bin(op, T.f64, l, r);
    case '%': return Bin('%', T.f64, reuse(scope, l), reuse(scope, r));
    case '**': return Call('porf_math_pow', [ l, r ], T.f64);
    default: return bitwiseOp(scope, op, l, r);
  }
};

const rawIntOp = (op, left, right) => {
  if (isWide(left) || isWide(right)) return null;
  const type = rawIntType(left, right);
  if (type == null) return null;
  const l = rawIntValue(T.u32, left);
  const r = rawIntValue(T.u32, right);
  // wrapping math in u32, the result back signed: a builtin's when its operands are, a program's always (but for >>>)
  const isSigned = type === T.i32 || !globalThis.precompile;
  const signed = v => isSigned ? Convert(T.i32, v, CONVERT_RANGE_KNOWN | CONVERT_SIGNED) : v;
  if (op === '>>>') return Bin('>>', T.u32, l, Bin('&', T.u32, r, Const(T.u32, 31)));
  if (op === '>>' && isSigned) return Bin('>>', T.i32, signed(l), signed(Bin('&', T.u32, r, Const(T.u32, 31))));
  if (op === '<<' || op === '>>') return signed(Bin(op, T.u32, l, Bin('&', T.u32, r, Const(T.u32, 31))));
  if (op === '&' || op === '|' || op === '^') return signed(Bin(op, T.u32, l, r));
  // only builtins wrap * and -, js arithmetic does not
  if ((op === '*' || op === '-') && globalThis.precompile) return signed(Bin(op, T.u32, l, r));
  return null;
};

// reuse, but copy variables too: a later operand may reassign them (x < (x = 1))
const snapshot = (scope, expr) => {
  const k = nKind(expr);
  if (k === K.Convert && nType(expr) === T.f64 && nKind(expr[N_B]) === K.Local && !globalThis.precompile) return Convert(T.f64, tmp(scope, nType(expr[N_B]), expr[N_B]), expr[N_C]);
  return k === K.Local || k === K.Global ? tmp(scope, nType(expr), expr) : reuse(scope, expr);
};
const reuseBefore = (scope, expr, nodes) => nodes.length > 0 ? snapshot(scope, expr) : reuse(scope, expr);

const bigintOps = { '+': 0, '-': 1, '*': 2, '/': 3, '%': 4, '**': 5, '&': 6, '|': 7, '^': 8, '<<': 9, '>>': 10, '>>>': 11 };

// any binary op on two values, types are inferred TYPES or null, gives a jsval
const performOp = (scope, op, left, right, leftType, rightType, noBigint = false) => {
  const boxedNumber = x => !globalThis.precompile && ((nKind(x) === K.Const && nType(x) === T.jsval) || (nKind(x) === K.Box && nKind(x[N_B]) === K.Const && x[N_B][N_A] === TYPES.number));
  const knownLeft = boxedNumber(left) ? TYPES.number : leftType, knownRight = boxedNumber(right) ? TYPES.number : rightType;
  const strict = op === '===' || op === '!==';
  const neg = op === '!=' || op === '!==';
  const eqEq = op === '==' || op === '===' || op === '!=' || op === '!==';
  const relOp = op === '<' || op === '<=' || op === '>' || op === '>=';
  const intCompare = o => {
    const l = exactInt(numValue(left)), r = l && exactInt(numValue(right));
    return r ? Bin(o, T.i64, l[0], r[0]) : Bin(o, T.f64, numValue(left), numValue(right));
  };
  const bothNum = knownLeft === TYPES.number && knownRight === TYPES.number;
  const isStr = ty => ty === TYPES.string || ty === TYPES.bytestring || ty === TYPES.stringobject;
  const boolBox = e => Box(e, Const(T.i32, TYPES.boolean));
  // unknown runtime type: full coercion path (StringToNumber/ToPrimitive)
  const numOperand = (node, ty) => {
    if (isRawNum(node) || ty === TYPES.number || ty === TYPES.bigint) return numValue(node);
    const v = reuse(scope, node);
    return Select(JvIsNum(v), JvNum(v), numValue(builtinCall(scope, numbersOnly(scope) ? '__ecma262_ToNumber' : '__ecma262_ToNumeric', [ v ])));
  };

  if (eqEq) {
    let r;
    const rawInt = rawIntType(left, right);
    if (comparesRaw(rawInt, left, right)) r = Bin(neg ? '!=' : '==', rawInt, rawIntValue(rawInt, left), rawIntValue(rawInt, right));
    else if ((knownLeft === TYPES.number || isRawNum(left)) && (knownRight === TYPES.number || isRawNum(right))) r = intCompare(neg ? '!=' : '==');
    else if (globalThis.precompile && !strict) {
      // builtins keep raw == (x == 0 pointer checks), see porf_loose_eq_raw
      r = Eq(2, left, right);
      if (neg) r = Un('!', T.i32, r);
    } else if (strict || (knownLeft != null && knownLeft === knownRight) || (isStr(knownLeft) && isStr(knownRight) && knownLeft !== TYPES.stringobject && knownRight !== TYPES.stringobject) ||
      knownLeft === TYPES.undefined || knownRight === TYPES.undefined) {
      r = Eq(strict, left, right);
      if (neg) r = Un('!', T.i32, r);
    } else {
      // porf_loose_eq gives 2 when coercion is needed (objects vs primitives, strings/BigInts vs numbers)
      const l = reuse(scope, left), rr = reuse(scope, right);
      r = tmp(scope, T.i32, Eq(false, l, rr));
      emitIf(scope, Bin('==', T.i32, r, Const(T.i32, 2)),
        () => assign(scope, r, builtinCall(scope, '__Porffor_looseEq', [ l, rr ], T.i32)));
      if (neg) r = Un('!', T.i32, r);
    }
    return boolBox(r);
  }

  // relational: porf_cmp gives -1/0/1, 2 = unordered/NaN so every compare is false
  if (relOp) {
    const rawInt = rawIntType(left, right);
    if (comparesRaw(rawInt, left, right)) return boolBox(Bin(op, rawInt, rawIntValue(rawInt, left), rawIntValue(rawInt, right)));
    if ((knownLeft === TYPES.number || isRawNum(left)) && (knownRight === TYPES.number || isRawNum(right))) return boolBox(intCompare(op));
    const numish = ty => ty === TYPES.number || ty === TYPES.boolean || ty === TYPES.undefined;
    const strish = ty => ty === TYPES.string || ty === TYPES.bytestring;
    const direct = (numish(knownLeft) && numish(knownRight)) || (strish(knownLeft) && strish(knownRight)) ||
      (knownLeft === TYPES.bigint && knownRight === TYPES.bigint);
    // coercion (objects, string vs number, mixed BigInts) goes through __Porffor_compare
    if (!direct && !globalThis.precompile) {
      includeBuiltin(scope, '__Porffor_compare');
      return boolBox(Cmp(left, right, op));
    }
    // builtins keep raw comparisons: no coercion, 3 compares false like unordered
    const c = reuse(scope, Cmp(left, right));
    let r;
    if (op === '<') r = Bin('==', T.i32, c, Const(T.i32, -1));
    else if (op === '>') r = Bin('==', T.i32, c, Const(T.i32, 1));
    else if (op === '<=') r = Bin('<=', T.i32, c, Const(T.i32, 0));
    else r = Bin('|', T.i32, Bin('==', T.i32, c, Const(T.i32, 0)), Bin('==', T.i32, c, Const(T.i32, 1)));
    return boolBox(r);
  }

  // - * / % on a value of unknown type: numbers inline, anything else one shared call (ToNumeric, BigInts, the mixing
  // error), instead of a BigInt check, then a number check and a ToNumeric call for each side inline at every operator
  const maybeNum = (x, known) => known == null || known === TYPES.number || isRawNum(x);
  if ((op === '-' || op === '*' || op === '/' || op === '%') && !globalThis.precompile && !scope.name?.startsWith?.('#shared_') &&
    maybeNum(left, knownLeft) && maybeNum(right, knownRight) && ((knownLeft == null && !isRawNum(left)) || (knownRight == null && !isRawNum(right)))) {
    const unknownL = knownLeft == null && !isRawNum(left), unknownR = knownRight == null && !isRawNum(right);
    const l = reuse(scope, unknownL ? coerceValue(left, T.jsval) : numValue(left));
    const r = reuse(scope, unknownR ? coerceValue(right, T.jsval) : numValue(right));
    // in a unit whose unknowns are no BigInts the call is ToNumber of each side, which throws on one
    const func = sharedFunc(numbersOnly(scope) ? `((a, b) => +a ${op} +b)` : `((a, b) => a ${op} b)`);
    const num = x => nType(x) === T.jsval ? JvNum(x) : x;
    const box = x => nType(x) === T.jsval ? x : Box(x, Const(T.i32, TYPES.number));
    const fast = unknownL && unknownR ? Bin('&&', T.i32, JvIsNum(l), JvIsNum(r)) : JvIsNum(unknownL ? l : r);
    return Select(fast, Box(numericOp(scope, op, num(l), num(r)), Const(T.i32, TYPES.number)), Call(func.index, [ box(l), box(r) ], func.retType));
  }

  const bigOp = bigintOps[op];
  if (bigOp !== undefined && !noBigint && mayHaveBigInt) {
    const binop = (l, r) => builtinCall(scope, '__Porffor_bigint_binop', [ Const(T.i32, bigOp), l, r ]);
    if (knownLeft === TYPES.bigint || knownRight === TYPES.bigint) return binop(left, right);
    const unknownBig = unknownMayBeBigInt(scope);
    const lMaybe = unknownBig && knownLeft == null && !isRawNum(left), rMaybe = unknownBig && knownRight == null && !isRawNum(right);
    // __Porffor_add takes BigInts itself
    if ((lMaybe || rMaybe) && !(op === '+' && (!globalThis.precompile || isStr(knownLeft) || isStr(knownRight)))) {
      const l = reuse(scope, left), r = reuse(scope, right);
      const isBig = x => Bin('==', T.i32, JvType(x), Const(T.i32, TYPES.bigint));
      // One side a number already (`x | 0`, `h >>> 15`, `n - 1`): a BigInt on the other can only throw (mixing the
      // two), so the BigInt operation is called for its error alone and the result is the numbers', an expression of
      // its own type where the two branches met in a boxed temp (and `(x | 0)` was read back as a double to be made
      // an integer again)
      const isNum = (x, known) => known === TYPES.number || isRawNum(x);
      if (op !== '+' && !globalThis.precompile && lMaybe !== rMaybe && isNum(lMaybe ? r : l, lMaybe ? knownRight : knownLeft)) {
        emitIf(scope, isBig(lMaybe ? l : r), () => exprStmt(scope, binop(l, r)));
        return performOp(scope, op, l, r, knownLeft, knownRight, true);
      }
      const out = tmp(scope, T.jsval);
      emitBigIntIf(scope, lMaybe && rMaybe ? Bin('|', T.i32, isBig(l), isBig(r)) : isBig(lMaybe ? l : r),
        () => assign(scope, out, binop(l, r)),
        () => assign(scope, out, coerceValue(performOp(scope, op, l, r, knownLeft, knownRight, true), T.jsval)));
      return out;
    }
  }

  // +: concat when either side is stringish, else numeric
  if (op === '+') {
    const primitive = t => t === TYPES.number || t === TYPES.boolean || t === TYPES.undefined || t === TYPES.bigint || isStr(t);
    // objects convert with ToPrimitive first
    const operand = (x, known) => {
      const v = reuse(scope, nType(x) === T.jsval ? x : valNumber(x));
      if (globalThis.precompile || primitive(known)) return v;
      const prim = builtinCall(scope, '__ecma262_ToPrimitive', [ v, makeString(scope, 'default') ]);
      return reuse(scope, known == null ? Select(jvIsObject(v, JvType(v)), prim, v) : prim);
    };
    if (isStr(knownLeft) || isStr(knownRight)) return concatStrings(scope, operand(left, knownLeft), operand(right, knownRight), knownLeft, knownRight);
    const rawType = rawAddType(left, right);
    if (rawType != null && (globalThis.precompile || rawType === T.f64 || rawType === T.ptr)) return Bin('+', rawType, Convert(rawType, left, rawType === T.i32 ? CONVERT_SIGNED : 0), Convert(rawType, right, rawType === T.i32 ? CONVERT_SIGNED : 0));
    if ((knownLeft === TYPES.number || isRawNum(left)) && (knownRight === TYPES.number || isRawNum(right))) return Box(Bin('+', T.f64, numValue(left), numValue(right)), Const(T.i32, TYPES.number));
    if (bothNum) return Box(Bin('+', T.f64, numValue(left), numValue(right)), Const(T.i32, TYPES.number));
    if (globalThis.precompile ? knownLeft == null || knownRight == null : !primitive(knownLeft) || !primitive(knownRight)) {
      const l = reuse(scope, nType(left) === T.jsval ? left : valNumber(left));
      const r = reuse(scope, nType(right) === T.jsval ? right : valNumber(right));
      if (globalThis.precompile) return Add(l, r);

      // off the number fast path
      return Select(Bin('&&', T.i32, JvIsNum(l), JvIsNum(r)), Box(Bin('+', T.f64, JvNum(l), JvNum(r)), Const(T.i32, TYPES.number)), builtinCall(scope, '__Porffor_add', [ l, r ]));
    }
    return Box(Bin('+', T.f64, numOperand(left, knownLeft), numOperand(right, knownRight)), Const(T.i32, TYPES.number));
  }

  // arithmetic and bitwise: mixing BigInt with non-BigInt throws
  const lb = knownLeft === TYPES.bigint, rb = knownRight === TYPES.bigint;
  if (lb !== rb && (lb || rb)) {
    if (knownLeft != null && knownRight != null)
      internalThrow(scope, 'TypeError', 'Cannot mix BigInts and non-BigInts in numeric expressions');
    else emitIf(scope, Bin('!=', T.i32, JvType(lb ? right : left), Const(T.i32, TYPES.bigint)),
      () => internalThrow(scope, 'TypeError', 'Cannot mix BigInts and non-BigInts in numeric expressions'));
  }

  const rawInt = rawIntOp(op, left, right);
  if (rawInt) return rawInt;

  return Box(numericOp(scope, op, numOperand(left, knownLeft), numOperand(right, knownRight)), Const(T.i32, TYPES.number));
};

const knownNullish = decl => {
  if (decl.type === 'Literal' && decl.value === null) return true;
  if (decl.type === 'Identifier' && decl.name === 'undefined') return true;

  return false;
};

// a + 'lit' + b + ...: a string from its second term on, so every later + is ToString(ToPrimitive(term)) appended.
// Joined in one allocation, as a template is, in the order the +s would convert them (PORF_NO_CONCAT_JOIN)
const concatChain = (scope, decl) => {
  if (globalThis.precompile || process.env.PORF_NO_CONCAT_JOIN) return null;
  const terms = [];
  let x = decl;
  while (x.type === 'BinaryExpression' && x.operator === '+') { terms.unshift(x.right); x = x.left; }
  terms.unshift(x);
  const strLit = t => (t.type === 'Literal' && typeof t.value === 'string') || t.type === 'TemplateLiteral';
  if (terms.length < 3 || !(strLit(terms[0]) || strLit(terms[1]))) return null;
  const parts = terms.map(t => {
    const known = knownType(scope, getNodeType(scope, t));
    const v = generate(scope, t);
    if (nKind(v) === K.Const || nKind(v) === K.JvConst) return v;
    const jv = reuse(scope, nType(v) === T.jsval ? v : valNumber(v));
    if (known === TYPES.number || known === TYPES.boolean || known === TYPES.undefined || knownStr(known)) return snapshot(scope, jv);
    const ty = reuse(scope, JvType(jv));
    // numbers and strings as they are; anything else converted now, before the next term runs
    const plain = Bin('||', T.i32, Bin('==', T.i32, ty, Const(T.i32, TYPES.number)),
      Bin('==', T.i32, Bin('|', T.i32, ty, Const(T.i32, 128)), Const(T.i32, TYPES.bytestring)));
    const out = tmp(scope, T.jsval);
    emitIf(scope, plain, () => assign(scope, out, jv), () => assign(scope, out,
      builtinCall(scope, '__ecma262_ToString', [ builtinCall(scope, '__ecma262_ToPrimitive', [ jv, makeString(scope, 'default') ]) ])));
    return out;
  });
  return StrJoin(parts);
};

// a read of a typed array of numbers known as one: a number, or undefined past its end
const numberElement = (scope, node) => node.type === 'MemberExpression' && node.computed && !node.optional && node._closureSlot == null && node.object.type !== 'Super' &&
  numberTypedArrays.includes(knownType(scope, getNodeType(scope, node.object))) && knownType(scope, getNodeType(scope, node.property)) === TYPES.number;
const BITWISE = new Set([ '|', '&', '^', '<<', '>>', '>>>' ]);
const numberSum = (scope, node) => numberElement(scope, node) || (node.type === 'BinaryExpression' && node.operator === '+' ?
  numberSum(scope, node.left) && numberSum(scope, node.right) : getNodeType(scope, node) === TYPES.number);
// how an operator takes such a read, so it need not be boxed: undefined is 0 to a bitwise one, NaN to the others
const elementAs = (scope, op, left, right) => {
  if (globalThis.precompile || process.env.PORF_NO_ELEMENT_AS) return null;
  if (BITWISE.has(op)) return T.i32;
  if (op === '<' || op === '>' || op === '<=' || op === '>=') return T.f64;
  if (op === '===' || op === '!==' || op === '==' || op === '!=') return [ left, right ].some(x => !numberElement(scope, x) && getNodeType(scope, x) === TYPES.number) ? T.f64 : null;
  return op === '-' || op === '*' || op === '/' || op === '%' || (op === '+' && numberSum(scope, left) && numberSum(scope, right)) ? T.f64 : null;
};
const generateOperand = (scope, node, as) => {
  if (as == null || !numberElement(scope, node)) return generate(scope, node);
  node._elementAs = as;
  const v = generate(scope, node);
  node._elementAs = null;
  return v;
};

const generateBinaryExp = (scope, decl) => {
  if (decl.operator === '+') {
    const joined = concatChain(scope, decl);
    if (joined) return joined;
  }
  if (decl.operator === '===' || decl.operator === '!==' || decl.operator === '==' || decl.operator === '!=') {
    if (nullishLiteral(decl.right)) mayLack(decl.left);
      else if (nullishLiteral(decl.left)) mayLack(decl.right);
  }
  if (decl.operator === 'in' && decl.left.type === 'PrivateIdentifier')
    return builtinCall(scope, '__Porffor_private_has', [ generate(scope, decl.left._map), generate(scope, decl.right) ]);

  if (decl.operator === 'instanceof') {
    if (definedKeys.has('#hasInstance')) includeBuiltin(scope, '__Porffor_object_hasInstanceUsed');

    const rightName = decl.right.name;
    if (rightName && !decl.right._resolvedVariable) {
      let checkType = TYPES[rightName.toLowerCase()];
      if (checkType != null && rightName === TYPE_NAMES[checkType] && rightName in builtinFuncs && !rightName.endsWith('Error') && rightName !== 'Object') {
        if (checkType === TYPES.number) checkType = TYPES.numberobject;
        else if (checkType === TYPES.boolean) checkType = TYPES.booleanobject;
        else if (checkType === TYPES.string) checkType = TYPES.stringobject;

        const value = reuse(scope, coerceValue(generate(scope, decl.left), T.jsval));
        const isType = Bin('==', T.i32, JvType(value), Const(T.i32, checkType));
        // whose prototypes have to be asked: proxies have their own type but their target's prototype, an object can have
        // the class's (#proto), and a value with own state another than its class's (#setProto)
        const asked = [];
        if (definedKeys.has('Proxy')) asked.push(Bin('==', T.i32, JvType(value), Const(T.i32, TYPES.proxy)));
        if (definedKeys.has('#proto ' + rightName)) asked.push(Bin('==', T.i32, JvType(value), Const(T.i32, TYPES.object)));
        if (definedKeys.has('#setProto') && !globalThis.precompile) asked.push(Bin('&&', T.i32, isType, checkType === TYPES.array ?
          Bin('!=', T.i32, Bin('&', T.i32, Load('i32', JvPtr(value), 12), Const(T.i32, -8)), Const(T.i32, 0)) :
          Un('!', T.i32, nullish(scope, builtinCall(scope, '__Porffor_object_underlyingIfAny', [ value ]), null))));
        const byType = Box(isType, Const(T.i32, TYPES.boolean));
        if (asked.length === 0) return byType;
        return Select(asked.reduce((a, b) => Bin('||', T.i32, a, b)), builtinCall(scope, '__Porffor_object_instanceof', [ value, generate(scope, decl.right) ]), byType);
      }
    }

    // copy the left value first: the right side may reassign it
    const left = tmp(scope, T.jsval, coerceValue(generate(scope, decl.left), T.jsval));
    if (!globalThis.precompile && !process.env.PORF_NO_INSTANCEOF_AT) {
      const right = reuse(scope, coerceValue(generate(scope, decl.right), T.jsval)), site = Const(T.i32, newProtoSites++);
      const ask = () => builtinCall(scope, '__Porffor_object_instanceofAt', [ left, right, site ]);
      if (definedKeys.has('#hasInstance')) return ask();
      const is = tmp(scope, T.i32, Call('porf_instance_at', [ left, right, site ], T.i32));
      emitIf(scope, Bin('<', T.i32, is, Const(T.i32, 0)), () => assign(scope, is, truthy(scope, ask(), TYPES.boolean)));
      return Box(is, Const(T.i32, TYPES.boolean));
    }
    return builtinCall(scope, '__Porffor_object_instanceof', [ left, generate(scope, decl.right) ]);
  }

  if (decl.operator === 'in') {
    // the builtin takes the object first, but the key is evaluated first
    const key = snapshot(scope, coerceValue(generate(scope, decl.left), T.jsval));
    if (globalThis.precompile) return builtinCall(scope, '__Porffor_object_in', [ generate(scope, decl.right), key ]);
    const obj = reuse(scope, coerceValue(generate(scope, decl.right), T.jsval));
    emitIf(scope, Un('!', T.i32, jvIsObject(obj, JvType(obj))), () => internalThrow(scope, 'TypeError', "Cannot use 'in' operator on a value that is not an object"));
    return builtinCall(scope, '__Porffor_object_in', [ obj, key ]);
  }

  // opt: x == null|undefined -> nullish(x)
  if (decl.operator === '==' || decl.operator === '!=') {
    const other = knownNullish(decl.right) ? decl.left : knownNullish(decl.left) ? decl.right : null;
    if (other) {
      let r = nullish(scope, generate(scope, other), getNodeType(scope, other));
      if (decl.operator === '!=') r = Un('!', T.i32, r);
      return Box(r, Const(T.i32, TYPES.boolean));
    }
  }

  // === a string literal through porf_str_is
  const strLit = x => x.type === 'Literal' && typeof x.value === 'string';
  // typeof x === 'string' and friends (not object/function, which proxies decide) check the type tag
  const typeofTypes = { string: [ TYPES.string, TYPES.bytestring ], number: [ TYPES.number ], boolean: [ TYPES.boolean ], undefined: [ TYPES.undefined ], symbol: [ TYPES.symbol ], bigint: [ TYPES.bigint ] };
  if ([ '===', '!==', '==', '!=' ].includes(decl.operator) && !globalThis.precompile) {
    const [ lit, t ] = strLit(decl.right) ? [ decl.right, decl.left ] : [ decl.left, decl.right ];
    if (strLit(lit) && t.type === 'UnaryExpression' && t.operator === 'typeof' && Object.hasOwn(typeofTypes, lit.value) && !ifIdentifierErrors(scope, t.argument) && getNodeType(scope, t.argument) == null) {
      const type = reuse(scope, JvType(generate(scope, t.argument)));
      const r = typeofTypes[lit.value].map(x => Bin('==', T.i32, type, Const(T.i32, x))).reduce((a, b) => Bin('||', T.i32, a, b));
      return Box(decl.operator[0] === '!' ? Un('!', T.i32, r) : r, Const(T.i32, TYPES.boolean));
    }
    // typeof x === 'object' / 'function' by tag, proxies at runtime
    if (strLit(lit) && t.type === 'UnaryExpression' && t.operator === 'typeof' && (lit.value === 'object' || lit.value === 'function') && !ifIdentifierErrors(scope, t.argument) && getNodeType(scope, t.argument) == null) {
      const arg = reuse(scope, generate(scope, t.argument));
      const type = reuse(scope, JvType(arg));
      const not = decl.operator[0] === '!';
      const bool = r => Box(not ? Un('!', T.i32, r) : r, Const(T.i32, TYPES.boolean));
      const named = [ TYPES.number, TYPES.boolean, TYPES.string, TYPES.bytestring, TYPES.undefined, TYPES.function, TYPES.symbol, TYPES.bigint ];
      return typeSwitch(scope, arg, null, [
        [ TYPES.proxy, () => bool(Call('porf_str_is', [ builtinCall(scope, '__Porffor_proxy_typeof', [ arg ]), JvPtr(makeString(scope, lit.value)), Const(T.u32, lit.value.length) ], T.i32)) ],
        [ 'default', () => bool(lit.value === 'function' ? Bin('==', T.i32, type, Const(T.i32, TYPES.function)) : Un('!', T.i32, typeIsOneOf(type, named))) ]
      ]);
    }
  }
  if ((decl.operator === '===' || decl.operator === '!==') && (strLit(decl.left) || strLit(decl.right))) {
    const [ lit, otherNode ] = strLit(decl.right) ? [ decl.right, decl.left ] : [ decl.left, decl.right ];
    const otherType = getNodeType(scope, otherNode);
    if ((otherType == null || otherType === TYPES.string || otherType === TYPES.bytestring) && byteStringable(lit.value)) {
      const other = coerceValue(generate(scope, otherNode), T.jsval);
      const r = Call('porf_str_is', [ other, JvPtr(makeString(scope, lit.value)), Const(T.u32, lit.value.length) ], T.i32);
      return Box(decl.operator === '!==' ? Un('!', T.i32, r) : r, Const(T.i32, TYPES.boolean));
    }
  }

  // the right operand may reassign a variable read by the left (x * (x = 1)): evaluate left first
  const as = elementAs(scope, decl.operator, decl.left, decl.right);
  let left = generateOperand(scope, decl.left, as);
  const leftType = getNodeType(scope, decl.left);
  const r = decl.right.type;
  if (r !== 'Literal' && !(r === 'Identifier' && !ifIdentifierErrors(scope, decl.right)) && r !== 'ThisExpression') {
    // bitwise ops only read ToUint32 of an exact integer left, so keep that instead (not a BigInt's)
    const exact = [ '|', '&', '^', '<<', '>>', '>>>' ].includes(decl.operator) && nKind(left) === K.Box && !(nKind(left[N_B]) === K.Const && left[N_B][N_A] === TYPES.bigint) && exactUint32(JvNum(left));
    left = exact ? valNumber(Convert(T.f64, snapshot(scope, exact[0]), 0)) : snapshot(scope, left);
  }
  const right = generateOperand(scope, decl.right, as);
  return performOp(scope, decl.operator, left, right, leftType, getNodeType(scope, decl.right));
};

const usesAnyType = types => {
  for (let i = 0; i < types.length; i++) {
    if (usedTypes.has(types[i])) return true;
  }

  return false;
};

const builtinGlobal = (name, type, init) => {
  if (!(name in globals)) globals[name] = { type };
  if (init !== undefined && !includedBuiltinGlobalInits.has(name)) {
    includedBuiltinGlobalInits.add(name);
    builtinGlobalInits.push(Assign(Global(name, type), init));
  }
  return Global(name, type);
};

const irBuiltinHelpers = (scope, name, def) => ({
  includeBuiltin: builtin => includeBuiltin(scope, builtin),
  typeUsed: x => typeUsed(scope, x),
  hasTry: () => { scope.hasTry = true; },
  // a builtin shadow is also the prototype's value
  funcRefPtr: name => JvPtr(funcRef(builtinShadow(name) ?? includeBuiltin(scope, name))),
  hasBuiltin: name => name in builtinFuncs,
  makeString: str => makeString(scope, str),
  charString,
  usesAnyType,
  hasFunc: name => funcIndex[name] != null,
  onFinalize,
  onLateFinalize,
  // strings are shared by content (with the program's too), other data (static arrays, scratch) stays the builtin's own
  remapData: id => {
    if (!def.data || !Object.hasOwn(def.data, id)) throw new Error(`${name}: missing precompiled data segment ${id}`);
    const width = def.dataStrings?.[id], bytes = def.data[id];
    let key = `builtin:${name}:${id}`;
    if (width) {
      let str = '';
      for (let i = 4; i < bytes.length; i += width === 'b' ? 1 : 2) str += String.fromCharCode(width === 'b' ? bytes[i] : bytes[i] | (bytes[i + 1] << 8));
      key = `#str:${width}:${str}`;
    }
    return dataSeg('builtins', key, bytes);
  },
  global: builtinGlobal,
  // define script globals once, then sync only changed bindings on access
  globalThisUserSync: (objJv, initial, sync) => {
    scope._hasFinalizer = true;
    onFinalize(() => {
      initial.length = sync.length = 0;
      const seen = new Set();
      const push = (key, value, appended = false, unset = false) => {
        seen.add(key);
        const exposed = preludeGlobals.get(key);
        if (exposed === false) return;
        const args = [ objJv, makeString(scope, key), appended ? Call('porf_str_seal', [ value ]) : value ];
        const last = builtinGlobal('#gsync_' + key, T.jsval);
        const save = Assign(last, value);
        const define = builtinCall(scope, '__Porffor_object_define', [ ...args, Const(T.i32, exposed ? 0b1010 : 0b1100) ]);
        const write = exposed ? define : builtinCall(scope, '__Porffor_object_set', args);
        const update = If(Bin('!=', T.u64, JvBits(value), JvBits(last)), [ write, save ], null);
        // globalThis.x properties only exist after assignment, eval vars stay configurable
        if (unset) initial.push(update);
          else initial.push(scriptVariables?.[key]?.inEval ? write : define, save);
        sync.push(update);
      };

      for (const name in topLevelFunc?.namedFuncBindings ?? {}) {
        if (name.includes('#') || seen.has(name)) continue;
        const func = topLevelFunc.namedFuncBindings[name];
        if (!func || func.internal || func.varBound) continue;
        push(name, funcRef(func));
      }

      for (const name in globals) {
        if (name.includes('#') || seen.has(name) || globals[name].metadata?.kind !== 'var') continue;
        const type = globals[name].type ?? T.jsval;
        push(name, type === T.jsval ? Global(name, T.jsval) : valNumber(Global(name, type)), globals[name].metadata.appended, globals[name].metadata.globalThisWrite);
      }
    });
  }
});

const includeIRBuiltinCallDeps = (scope, node) => {
  if (node == null || typeof node !== 'object') return;
  if (Array.isArray(node)) {
    if (isIrNode(node) && nKind(node) === K.Call && typeof node[N_A] === 'string' && node[N_A] in builtinFuncs) {
      includeBuiltin(scope, node[N_A]);
    }

    for (let i = 0; i < node.length; i++) includeIRBuiltinCallDeps(scope, node[i]);
    return;
  }

  for (const x of Object.values(node)) includeIRBuiltinCallDeps(scope, x);
};

const materializeIRBuiltin = (func, name, def) => {
  const params = (def.params ?? []).map(p => Array.isArray(p) ? { name: p[0], type: p[1] } : { name: p.name, type: p.type });
  func.params = params;
  func.retType = def.retType ?? T.jsval;
  func.returnType = def.returnType;
  func.returnTypes = def.returnTypes;
  func.constr = !!def.constr;
  func.async = func.hasAwait = !!def.async;
  func.locals = Object.create(null);
  for (const p of func.params) func.locals[p.name] = { type: p.type, metadata: { param: true } };
  if (def.localTypes) {
    for (let i = 0; i < def.localTypes.length; i++) {
      const localName = def.localNames?.[i] ?? `l${i}`;
      if (!(localName in func.locals)) func.locals[localName] = { type: def.localTypes[i] };
    }
  }
  if (def.localMetadata) {
    for (let i = 0; i < def.localMetadata.length; i += 2) {
      const localName = def.localNames?.[def.localMetadata[i]] ?? `l${def.localMetadata[i]}`;
      func.locals[localName] ??= { type: def.localTypes?.[def.localMetadata[i]] ?? T.jsval };
      func.locals[localName].metadata = { type: def.localMetadata[i + 1] };
    }
  }
  func.jsLength = def.jsLength ?? func.params.filter(p => p.name[0] !== '#').length;
  if (!globalThis.precompile && def.memberReads) for (const x of def.memberReads) memberDemands.add(x);

  const helpers = irBuiltinHelpers(func, name, def);
  const bodyFn = typeof def.body === 'function' ? def.body : null;
  func.body = globalThis.precompile ? [] : bodyFn ? bodyFn(helpers) : def.body;
  if (!globalThis.precompile && def.globalInits) {
    for (const initName in def.globalInits) {
      if (includedBuiltinGlobalInits.has(initName)) continue;
      includedBuiltinGlobalInits.add(initName);
      const initFn = def.globalInits[initName];
      const init = initFn(helpers);
      builtinGlobalInits.push(init);
      if (!initFn.precompiled) includeIRBuiltinCallDeps(func, init);
    }
  }
  if (!bodyFn?.precompiled) includeIRBuiltinCallDeps(func, func.body);
  if (func.returnTypes) {
    for (const x of func.returnTypes) typeUsed(func, x);
  } else if (func.returnType != null) {
    typeUsed(func, func.returnType);
  }
  return func;
};

const irBuiltin = (name, def) => {
  const func = {
    internal: true,
    name,
    index: currentFuncIndex++,
    params: [],
    constr: false,
    locals: Object.create(null)
  };

  addFunc(func);
  funcsByIndex[func.index] = func;
  setFuncIndex(name, func.index);
  return materializeIRBuiltin(func, name, def);
};

const asmFunc = (name, func) => {
  const existing = builtinFuncByName(name);
  if (existing) {
    if (!existing.body && existing.generate) existing.generate();
    return existing;
  }

  if (func.body) return irBuiltin(name, func);

  throw new Error(`${name} has no IR built-in`);
};

const ownIterators = new Set([ '__Porffor_array_spread', '__Porffor_iterator_get', '__Porffor_iterator_owned', '__Array_from', 'Set', 'Map' ]);
const includeBuiltin = (scope, builtin) => {
  // regexps can exist without a literal (RegExp()), generic gets on them need the lazy prototype
  if (builtinFuncs[builtin]?.returnType === TYPES.regexp || builtin === 'RegExp') {
    typeUsed(scope, TYPES.regexp);
    if (!('#get___RegExp_prototype' in funcIndex)) includeBuiltin(scope, '#get___RegExp_prototype');
  }

  const func = asmFunc(builtin, builtinFuncs[builtin]);
  // dynamic calls of proxies go through their apply/construct traps
  if (builtin === 'Proxy') {
    includeBuiltin(scope, '__Porffor_proxy_call').indirect = true;
    // Proxy returns any, and typeof's case for them is only made for types in use
    typeUsed(scope, TYPES.proxy);
  }
  // porf_throw hands uncaught errors to it
  if (builtin === '__Porffor_setFatalHook') includeBuiltin(scope, '__Porffor_fatal');
  // what stores into a guarded array ask
  if ((builtin === '__Porffor_array_guard' || builtin === '__Array_prototype_push') && !globalThis.precompile) includeBuiltin(scope, '__Porffor_array_askedSet');
  // these take an array, a map, a set or a typed array in place
  if (ownIterators.has(builtin) && !globalThis.precompile && (definedKeys.has('#ownIterator') || definedKeys.has('#arrayIterator'))) {
    includeBuiltin(scope, '__Porffor_iterator_ownUsed');
    memberDemands.add('Symbol_iterator');
  }
  // these read @@iterator off any iterable
  if ((builtin === '__Porffor_iterator_flattenable' || builtin === '__Porffor_iterator_getSync' || builtin === '__Iterator_concat') && !globalThis.precompile) memberDemands.add('Symbol_iterator');
  return func;
};
const builtinCall = (scope, name, args, retType) => {
  const f = name in builtinFuncs ? includeBuiltin(scope, name) : null;
  if (!f) return Call(name, args, retType ?? T.jsval);

  return Call(f.index, args.map((arg, i) => coerceValue(arg, f.params[i]?.type ?? T.jsval)), retType ?? f.retType ?? T.jsval);
};

const assignmentOp = op => op.slice(0, -1) || '=';
const logicalChecks = { '||': falsy, '&&': truthy, '??': nullish };

// short-circuit && / || / ??: right is generated lazily inside the branch
const generateLogicExp = (scope, decl, valueUnused = false) => {
  const check = logicalChecks[decl.operator];
  mayLack(decl.left);
  const res = tmp(scope, T.jsval, coerceValue(generate(scope, decl.left), T.jsval));
  emitIf(scope, check(scope, res, getNodeType(scope, decl.left)), () => {
    if (valueUnused) exprStmt(scope, generate(scope, decl.right, undefined, true));
      else assign(scope, res, coerceValue(generate(scope, decl.right), T.jsval));
  });
  return res;
};

const getInferred = (scope, name, global = false) => {
  if (!global && scope.loopTypes?.has(name)) return scope.loopTypes.get(name);
  const metadata = getVarMetadata(scope, name, global);
  const isConst = metadata?.kind === 'const';
  if (global) {
    // later writes can change it, builtins keep their initial type
    const settled = metadata && (globalThis.precompile || !metadata.writes || (scope.topLevel && !metadata.foreignWrite) || (metadata.storageType === TYPES.number && globalInfer[name] === TYPES.number));
    if (name in globalInfer && (isConst || (settled && inferLoopPrev.length === 0))) return globalInfer[name];
  } else if (scope.inferTree) {
    for (let i = scope.inferTree.length - 1; i >= 0; i--) {
      const x = scope.inferTree[i];
      // todo/opt: do not just wipe the infer tree for loops
      if (name in x) return isConst || i >= (scope.inferLoopStart ?? 0) ? x[name] : null;
    }
  }

  return null;
};

const setInferred = (scope, name, type, global = false) => {
  const isConst = getVarMetadata(scope, name, global)?.kind === 'const';
  scope.inferTree ??= [ Object.create(null) ];

  if (global) {
    // set inferred type in global if not already and not in a loop, else make it null
    globalInfer[name] = name in globalInfer || (!isConst && inferLoopPrev.length > 0) ? null : type;
  } else {
    for (const assigned of inferLoopAssigned) assigned.add(name);
    for (const assigned of inferBranchAssigned) assigned.add(name);

    const top = scope.inferTree.at(-1);
    top[name] = type;

    // invalidate inferred type above if mismatched
    for (let i = scope.inferTree.length - 2; i >= 0; i--) {
      const x = scope.inferTree[i];
      if (name in x && x[name] !== type) x[name] = null;
    }
  }
};

const getType = (scope, name) => {
  if (name in builtinVars) return builtinVars[name].type ?? TYPES.number;

  let metadata, global = false, bound = false;
  if (name in scope.locals) {
    bound = true;
    metadata = scope.locals[name].metadata;
    // raw int locals hold numbers unless annotated otherwise
    if (scope.locals[name].type === T.f64 || (scope.locals[name].type === T.i64 && !globalThis.precompile) || (scope.locals[name].type === T.i32 && metadata?.type == null)) return TYPES.number;
  } else if (name in globals) {
    bound = true;
    if (globals[name].type === T.f64) return TYPES.number;
    metadata = globals[name].metadata; global = true;
  }

  if (name === 'arguments' && !scope.arrow) return TYPES.array;
  if (metadata?.type != null) return metadata.type;

  const inferred = getInferred(scope, name, global);
  if (inferred != null) return inferred;

  if (!bound && hasFuncWithName(name)) return TYPES.function;
  return null;
};

// record the compile-time inference on assignment (the runtime type travels with the jsval)
const setType = (scope, name, type, noInfer = false) => {
  const known = knownType(scope, type);
  typeUsed(scope, known);

  let metadata, global = false;
  if (name in scope.locals) metadata = scope.locals[name].metadata;
  else if (name in globals) { metadata = globals[name].metadata; global = true; }

  if (metadata?.type != null) return; // annotated type is fixed
  if (!noInfer) setInferred(scope, name, known, global);
};

// top-level `this` is undefined in modules, scripts get the global object even if strict
const moduleThis = scope => scope.ast?.type === 'Program' && !scope.ast._script && (Prefs.module || scope.ast._module);

// the names an expression itself assigns, or null
const writtenVars = node => {
  if (node == null || typeof node !== 'object' || isFuncType(node.type)) return null;
  if (node._writtenVars !== undefined) return node._writtenVars;
  let names = null;
  const add = x => { if (x) names = names ? new Set([ ...names, ...x ]) : x; };
  const target = x => {
    if (x == null || typeof x !== 'object' || x.type === 'MemberExpression') return;
    if (x.type === 'Identifier') return add(new Set([ x.name ]));
    for (const k in x) if (k[0] !== '_') target(x[k]);
  };
  if (node.type === 'AssignmentExpression') target(node.left);
  if (node.type === 'UpdateExpression') target(node.argument);
  for (const k in node) if (k[0] !== '_') add(writtenVars(node[k]));
  return node._writtenVars = names;
};

const getNodeType = (scope, node) => {
  if (node._type != null) return knownType(scope, node._type);

  let ret = null;
  if (node.type === 'TSAsExpression') ret = extractTypeAnnotation(node).type;
  else if (node.type === 'Literal') {
    if (node.bigint != null) ret = TYPES.bigint;
    else if (node.regex) ret = TYPES.regexp;
    else if (typeof node.value === 'string' && byteStringable(node.value)) ret = TYPES.bytestring;
    else ret = TYPES[typeof node.value] ?? null;
  }
  else if (isFuncType(node.type)) ret = node.type.endsWith('Declaration') ? TYPES.undefined : TYPES.function;
  else if (node.type === 'Identifier') {
    if (node._closureFunc && !(node.name in scope.locals))
      return getNodeType(scope, closureEnvNode(scope, node.name, node._closureFunc));
    if (!node._skipClosureOwnLocals && scope.closureOwnLocals?.[node.name] && !closureOwnLocalReadIsLocal(scope, node.name))
      return getNodeType(scope, closureEnvNode(scope, node.name, scope.ast));
    if (scope._feedbackFast && scope._feedbackPlan.has(node._resolvedVariable?.node)) return TYPES.number;
    ret = getType(scope, node.name);
    // a module's const array read in a function generated before its declaration (one named by an earlier statement
    // of the module): the declaration has not given the name its type yet, what it is made by has
    if (ret == null && node._resolvedVariable?.scope?.type === 'Program' && constArray(node)) ret = TYPES.array;
  }
  else if (node.type === 'ObjectExpression' || node.type === 'Super') ret = TYPES.object;
  else if (node.type === 'CallExpression' || node.type === 'NewExpression') {
    let name = node.callee.name;
    if (node.type === 'NewExpression' && (name == null || !builtinShadowed(scope, name))) {
      if (name === 'Number') ret = TYPES.numberobject;
      else if (name === 'Boolean') ret = TYPES.booleanobject;
      else if (name === 'String') ret = TYPES.stringobject;
      else { const tn = name?.toLowerCase(); if (tn != null && TYPES[tn] != null) ret = TYPES[tn]; }
    }
    if (ret == null && node.type === 'CallExpression' && node.callee._builtinThis) ret = TYPES[node.callee._builtinThis.toLowerCase()];
    if (ret == null && node.type === 'CallExpression' && node.callee.type === 'MemberExpression' && !node.callee.computed &&
        typedArraySameTypeMethods.includes(node.callee.property.name)) {
      const t = knownType(scope, getNodeType(scope, node.callee.object));
      if (TYPED_ARRAY_TYPES.includes(t)) ret = t;
    }
    if (ret == null) {
      // x.call(...) has x's return type, except comptime builtins
      if (name == null && node.callee.type === 'MemberExpression' && node.callee.property.name === 'call' && !builtinFuncs[node.callee.object.name]?.comptime) name = node.callee.object.name;
      if (name != null) {
        const func = resolveNamedFunction(scope, name) ?? funcByName(name);
        if (node.type === 'CallExpression' && (func?.generator || func?.async)) ret = func.async
          ? (func.generator ? TYPES.__porffor_asyncgenerator : TYPES.promise)
          : TYPES.__porffor_generator;
        else if (func?.returnType != null) ret = func.returnType;
        else if (name in builtinFuncs && builtinFuncs[name].returnType != null && !builtinShadowed(scope, name)) ret = builtinFuncs[name].returnType;
      }
    }
  }
  else if (node.type === 'ExpressionStatement') ret = getNodeType(scope, node.expression);
  else if (node.type === 'AssignmentExpression') {
    const op = assignmentOp(node.operator);
    ret = op === '='
      ? getNodeType(scope, node.right)
      : getNodeType(scope, { type: logicalChecks[op] ? 'LogicalExpression' : 'BinaryExpression', left: node.left, right: node.right, operator: op });
  }
  else if (node.type === 'ArrayExpression') ret = TYPES.array;
  else if (node.type === 'BinaryExpression') {
    if (['==', '===', '!=', '!==', '>', '>=', '<', '<=', 'instanceof', 'in'].includes(node.operator)) ret = TYPES.boolean;
    else {
      const stack = [ node ], written = globalThis.precompile ? null : writtenVars(node);
      let anyBigint = false, anyKnown = false, anyUnknown = false, anyNumeric = false, anyStringLike = false, anyString = false, allBytes = true, allNumeric = true, allPrimitive = true;
      while (stack.length !== 0) {
        const n = stack.pop();
        if (n.type === 'BinaryExpression' && n.operator === node.operator) {
          stack.push(n.right, n.left);
          continue;
        }

        // v + (v = 2): v's type now is not the one it was read with
        const known = written !== null && n.type === 'Identifier' && written.has(n.name) && (scope.locals[n.name]?.type ?? T.jsval) === T.jsval ? null
          // a number or undefined, which count the same here
          : !globalThis.precompile && numberElement(scope, n) ? TYPES.undefined : getNodeType(scope, n);
        if (known === TYPES.bigint) anyBigint = true;
        if (known != null) anyKnown = true;
          else anyUnknown = true;
        // ToNumeric of these is never a BigInt, so the result is a Number (or a mixing TypeError)
        if (known === TYPES.number || known === TYPES.boolean || known === TYPES.undefined || known === TYPES.string || known === TYPES.bytestring) anyNumeric = true;
        if (known === TYPES.string || known === TYPES.bytestring || known === TYPES.stringobject) anyStringLike = true;
        if (known === TYPES.string || known === TYPES.stringobject) anyString = true;
        if (known !== TYPES.bytestring) allBytes = false;
        if (known !== TYPES.number && known !== TYPES.boolean && known !== TYPES.undefined) allNumeric = false;
        if (known !== TYPES.number && known !== TYPES.boolean && known !== TYPES.undefined && known !== TYPES.bigint) allPrimitive = false;
      }

      // + of a BigInt and a string or object may concat instead
      if (anyBigint && (node.operator !== '+' || allPrimitive)) ret = TYPES.bigint;
      else if (node.operator !== '+') ret = anyUnknown && !anyNumeric && unknownMayBeBigInt(scope) && bigintOps[node.operator] !== undefined ? null : TYPES.number; // unknown operands may be BigInts
      // unknown operands and objects may convert to strings
      else if (globalThis.precompile ? anyKnown && !anyStringLike : allNumeric) ret = TYPES.number;
      else if (anyString) ret = TYPES.string;
      else if (allBytes) ret = TYPES.bytestring;
      else ret = null; // string or number, only known at runtime
    }
  }
  else if (node.type === 'UnaryExpression') {
    if (node.operator === '!') ret = TYPES.boolean;
    else if (node.operator === 'void') ret = TYPES.undefined;
    else if (node.operator === 'delete') ret = TYPES.boolean;
    else if (node.operator === 'typeof') ret = TYPES.bytestring;
    else {
      const argType = getNodeType(scope, node.argument);
      ret = argType === TYPES.bigint ? TYPES.bigint : (argType == null && unknownMayBeBigInt(scope) && (node.operator === '-' || node.operator === '~') ? null : TYPES.number);
    }
  }
  else if (node.type === 'UpdateExpression') {
    const argType = getNodeType(scope, node.argument);
    ret = argType === TYPES.bigint ? TYPES.bigint : argType == null && unknownMayBeBigInt(scope) ? null : TYPES.number;
  }
  else if (node.type === 'MemberExpression' && constMember(node)) ret = getNodeType(scope, constMember(node));
  else if (node.type === 'MemberExpression') {
    const name = node.computed ? null : node.property.name;
    if (name === 'length' && (hasFuncWithName(node.object.name) || Prefs.fastLength)) ret = TYPES.number;
    else {
      const objType = getNodeType(scope, node.object);
      if (objType != null && name === 'length' && (objType & TYPE_FLAGS.length) !== 0) ret = TYPES.number;
    }
  }
  else if (node.type === 'TemplateLiteral') {
    // substitutions can make it a utf-16 string
    const types = node.expressions.map(x => knownType(scope, getNodeType(scope, x)));
    if (types.includes(TYPES.string) || !node.quasis.every(x => byteStringable(x.value.cooked))) ret = TYPES.string;
      else if (types.every(t => t === TYPES.number || t === TYPES.boolean || t === TYPES.undefined || t === TYPES.bigint || t === TYPES.bytestring)) ret = TYPES.bytestring;
  }
  else if (node.type === 'TaggedTemplateExpression') ret = getNodeType(scope, { type: 'CallExpression', callee: node.tag, arguments: [] });
  else if (node.type === 'ThisExpression') {
    if (node._closureThisFunc) return getNodeType(scope, closureEnvNode(scope, '#this', node._closureThisFunc));
    if (scope.overrideThisType) ret = scope.overrideThisType;
    else if (scope.overrideThis) ret = getNodeType(scope, scope.overrideThis);
    else if (moduleThis(scope)) ret = TYPES.undefined;
    else if (!scope.constr && !scope.method) ret = getType(scope, 'globalThis');
    else ret = null; // runtime `this` type
  }
  else if (node.type === 'MetaProperty')
    ret = (scope.constr || node._binding) && node.meta.name === 'new' && node.property.name === 'target' ? null : TYPES.undefined;
  else if (node.type === 'SequenceExpression') ret = getNodeType(scope, node.expressions.at(-1));
  else if (node.type === 'ChainExpression') ret = getNodeType(scope, node.expression);
  else if (node.type === 'BlockStatement') ret = getNodeType(scope, getLastNode(node.body));
  else if (node.type === 'LabeledStatement') ret = getNodeType(scope, node.body);
  else if (node.type.endsWith('Statement') || node.type.endsWith('Declaration')) ret = TYPES.undefined;

  if (!node._doNotMarkTypeUsed) typeUsed(scope, ret);
  return ret;
};

const generateLiteral = (scope, decl) => {
  if (decl.bigint != null) {
    // one that fits inline is its value (0 as a negative literal has no sign)
    const text = String(decl.bigint).replaceAll('_', ''), magnitude = BigInt(text.replace(/^-/, ''));
    if (magnitude < 0x8000000000000n)
      return Box(Const(T.f64, magnitude === 0n ? 0 : Number(magnitude) * (text[0] === '-' ? -1 : 1)), Const(T.i32, TYPES.bigint));

    return builtinCall(scope, '__Porffor_bigint_fromString', [ makeString(scope, decl.bigint) ]);
  }

  if (decl.value === null) return valNull();

  switch (typeof decl.value) {
    case 'number':
      return valNum(decl.value);

    case 'boolean':
      return valBool(decl.value);

    case 'string':
      // intrinsic paths ('%Date.prototype.getDay%') read the method by a dynamic key
      if (!globalThis.precompile && decl.value.includes('.prototype.')) for (const m of decl.value.matchAll(/\.prototype\.([\w$]+)/g)) memberDemands.add(m[1]);
      return makeString(scope, decl.value);
  }

  if (decl.regex) {
    // todo/opt: aot-compile compile-time-known regexes
    // literals use the intrinsic constructor, not the mutable global RegExp binding
    return builtinCall(scope, '__Porffor_regex_compile', [
      generate(scope, { type: 'Literal', value: decl.regex.pattern }),
      generate(scope, { type: 'Literal', value: decl.regex.flags })
    ]);
  }
};

const generateExp = (scope, decl) => {
  if (decl.directive === 'use strict') {
    scope.strict = true;
    return valUndefined();
  }

  if (!scope.inEval) return generate(scope, decl.expression, undefined, true);

  setCompletion(scope, generate(scope, decl.expression));
  return valUndefined();
};

// eval code's completion value, kept in the scope.inEval local
const completion = scope => {
  allocVar(scope, scope.inEval);
  return Local(scope.inEval, T.jsval);
};
const setCompletion = (scope, value) => assign(scope, completion(scope), coerceValue(value, T.jsval));
// these complete with undefined unless their body has a value
const completionResets = new Set([ 'IfStatement', 'WhileStatement', 'DoWhileStatement', 'ForStatement', 'ForInStatement', 'ForOfStatement', 'SwitchStatement', 'TryStatement', 'WithStatement' ]);

const generateSequence = (scope, decl) => {
  const exprs = decl.expressions;
  for (let i = 0; i < exprs.length - 1; i++) exprStmt(scope, generate(scope, exprs[i]));
  return generate(scope, exprs[exprs.length - 1]);
};

const generateChain = (scope, decl, expr = x => generate(scope, x)) => {
  const label = fresh(scope);
  const res = tmp(scope, T.jsval);
  const prevLabel = scope.chainLabel, prevRes = scope.chainRes;
  scope.chainLabel = label;
  scope.chainRes = res;

  // the rest may not run
  inferBranchStart(scope);
  const body = collect(scope, () => assign(scope, res, expr(decl.expression)));
  inferBranchEnd(scope);

  scope.chainLabel = prevLabel;
  scope.chainRes = prevRes;

  stmt(scope, BlockStmt(body, label));
  return res;
};

const getObjProp = (obj, prop) => objectHack(memberNode(
  identNode(obj), identNode(prop), false, { optional: false }
));

const protoOwnerOf = name => name.slice(2, name.indexOf('_prototype'));
const primitiveOwners = new Set([ 'String', 'ByteString', 'Number', 'Boolean', 'Symbol', 'BigInt', 'Object' ]);
const ERROR_TYPES = Object.values(TYPES).filter(x => x >= TYPES.error && x <= TYPES.suppressederror);
const iteratorProtoTypes = [ TYPES.object, TYPES.__porffor_generator, ...ITERATOR_TYPES ];
const inheritedProtoTypes = { Iterator: iteratorProtoTypes, Porffor_AsyncIterator: [ TYPES.object, TYPES.__porffor_asyncgenerator ] };
const protoOwnerTypes = owner => {
  if (owner === 'TypedArray') return TYPED_ARRAY_TYPES;
  if (owner === 'Error') return ERROR_TYPES;
  const t = TYPES[owner.toLowerCase()] ?? TYPES['__' + owner.toLowerCase()];
  return t == null ? [] : [ t ];
};


const aliasPrimObjsBC = bc => {
  const add = (x, y) => {
    if (bc[x] == null) return;

    // intentionally duplicate to avoid extra bc for prim objs as rarely used
    bc[y] ??= bc[x];
  };

  add(TYPES.boolean, TYPES.booleanobject);
  add(TYPES.number, TYPES.numberobject);
  add(TYPES.string, TYPES.stringobject);
};

// some array, map, set or typed array may have a Symbol.iterator of its own: one that has is iterated through its record
const ownIteration = () => !globalThis.precompile && definedKeys.has('#ownIterator');
const iteratorRecord = (scope, value, known, inPlace, getter = '__Porffor_iterator_get', typedInPlace = true) => {
  if (definedKeys.has('#arrayIterator')) {
    includeBuiltin(scope, '__Porffor_array_iteratorPatched');
    inPlace = inPlace.filter(x => x !== TYPES.array);
  }
  const placed = inPlace.includes(known) || (typedInPlace && known >= TYPES.uint8clampedarray && known <= TYPES.float64array);
  const own = ownIteration();
  if (placed && (!own || known === TYPES.string || known === TYPES.bytestring)) return null;

  // linked so a throw leaving the loop or pattern closes it
  const rec = tmp(scope, T.jsval);
  const open = () => {
    assign(scope, rec, builtinCall(scope, getter, [ value ]));
    stmt(scope, Call('porf_iter_link', [ rec ], T.none));
  };
  const openOwned = () => {
    const owned = JvTruthy(builtinCall(scope, '__Porffor_iterator_owned', [ value ]));
    emitIf(scope, known === TYPES.array ? Bin('&&', T.i32, Bin('!=', T.i32, Bin('&', T.i32, Load('i32', JvPtr(value), 12), Const(T.i32, -8)), Const(T.i32, 0)), owned) : owned, open);
  };
  if (placed) {
    assign(scope, rec, valUndefined());
    openOwned();
    return rec;
  }
  if (known != null) {
    open();
    return rec;
  }

  assign(scope, rec, valUndefined());
  const t = reuse(scope, JvType(value));
  if (inPlace.length === 0) open();
    else emitIf(scope, Un('!', T.i32, !typedInPlace ? typeIsOneOf(t, inPlace) : Bin('|', T.i32, typeIsOneOf(t, inPlace),
      Bin('&', T.i32,
        Bin('>=', T.i32, t, Const(T.i32, TYPES.uint8clampedarray)),
        Bin('<=', T.i32, t, Const(T.i32, TYPES.float64array))))), open, own ? openOwned : null);
  return rec;
};

const closeIterator = (scope, rec, isAwait = false) => emitIf(scope, Bin('!=', T.jsval, rec, valUndefined()), () => {
  stmt(scope, Call('porf_iter_unlink', [], T.none));
  exprStmt(scope, isAwait ? awaitValue(scope, builtinCall(scope, '__Porffor_iterator_closeAsync', [ rec ])) : builtinCall(scope, '__Porffor_iterator_close', [ rec ]));
});
const iteratorDone = rec => Bin('!=', T.i32, Load('i32', Load('u32', JvPtr(rec), 4), 16), Const(T.i32, 0));

const getKnownThisSlots = node => {
  const slots = new Set();
  const walk = node => {
    if (!node || typeof node !== 'object') return;

    if (node.type === 'AssignmentExpression' &&
        node.left?.type === 'MemberExpression' &&
        node.left.object?.type === 'ThisExpression' &&
        node.left.property?.type === 'Identifier') {
      slots.add(node.left.property.name);
      walk(node.right);
      return;
    }

    // Object.defineProperty(this, 'id', …), Object.defineProperties(this, { … }): resolved to their builtins by now
    if (node.type === 'CallExpression' && node.arguments[0]?.type === 'ThisExpression') {
      const [ , at ] = node.arguments, how = node.callee.name;
      if (how === '__Object_defineProperty' && typeof at?.value === 'string') slots.add(at.value);
      if (how === '__Object_defineProperties' && at?.type === 'ObjectExpression') for (const p of at.properties) if (!p.computed && p.key) slots.add(p.key.name ?? String(p.key.value));
    }

    if (isFuncType(node.type)) {
      return;
    }

    for (const key in node) {
      if (key[0] === '_') continue;

      const value = node[key];
      if (value == null || typeof value !== 'object') continue;

      if (Array.isArray(value)) {
        for (const item of value) walk(item);
        continue;
      }

      if (value.type) {
        walk(value);
      }
    }
  };

  if (node.type === 'ClassDeclaration' || node.type === 'ClassExpression') {
    for (const x of node.body.body) {
      if (x.type === 'PropertyDefinition' && !x.static && x.key?.type === 'Identifier') {
        slots.add(x.key.name);
      }

      if (x.kind === 'constructor' && x.value?.body) walk(x.value.body);
    }

    // a parent's fields too: the first instance (a singleton's only one) else outgrows its room
    if (!process.env.PORF_NO_SUPER_SLOTS) {
      const up = node.superClass?.type === 'Identifier' ? classThisSlots.get(node.superClass.name) : null;
      if (up) for (const k of up) slots.add(k);
      if (node.id?.name) classThisSlots.set(node.id.name, slots);
    }
  } else if (isFuncType(node.type)) {
    walk(node.body);
  }

  return slots;
};

const classThisSlots = new Map();

const createThisArg = (scope, decl, calleeVal = null) => {
  const name = decl.callee?.name;
  if (decl._new) {
    if (!decl._forceCreateThis && globalThis.precompile) return valNull();

    // a builtin constructor creates its own `this` -> null, unless a user binding
    // shadows it (then it's a plain constructor needing a real `this`)
    if (!decl._forceCreateThis && name in builtinFuncs && !builtinShadowed(scope, name)) return valNull();

    // a fresh object whose prototype is callee.prototype
    // `var A = class` isn't resolved to its function: by its name then (it is only a size)
    const knownSlots = name ? resolveNamedFunction(scope, name)?.knownThisSlots?.size ?? (globalThis.precompile ? null : classThisSlots.get(name)?.size) : null;
    let knownSlotCount = knownSlots == null ? 4 : Math.max(knownSlots, 2);
    if (knownSlotCount > 4) {
      let capacity = 8;
      while (capacity < knownSlotCount) capacity *= 2;
      knownSlotCount = capacity;
    }

    // callee.prototype through a cache per site (__Porffor_object_newProtoCached) when the callee is at hand
    const fnVal = calleeVal ?? (decl.callee?.type === 'Identifier' ? generate(scope, decl.callee) : null);
    if (fnVal && sitedNew(scope) && !process.env.PORF_NO_NEW_MISS)
      return reuse(scope, builtinCall(scope, '__Porffor_object_newSiteMiss', [ Const(T.i32, knownSlotCount), fnVal, Const(T.i32, newProtoSites++), newSite(scope) ]));
    const proto = fnVal ? builtinCall(scope, '__Porffor_object_newProtoCached', [ fnVal, Const(T.i32, newProtoSites++) ])
      : generate(scope, getObjProp(decl.callee, 'prototype'));
    if (sitedNew(scope)) return reuse(scope, builtinCall(scope, '__Porffor_object_newFromProtoAt', [ Const(T.i32, knownSlotCount), proto, newSite(scope) ]));
    return reuse(scope, builtinCall(scope, '__Porffor_object_newFromProto', [ Const(T.i32, knownSlotCount), proto ]));
  }

  // primitive receivers of builtin prototype methods get boxed (ToObject)
  if (name && name.startsWith('__')) {
    const obj = decl.callee._builtinThis ?? name.slice(2, name.indexOf('_', 2));
    if (name.includes('_prototype_') && ['Object', 'String', 'Boolean', 'Number'].includes(obj)) {
      return generate(scope, { type: 'NewExpression', callee: { type: 'Identifier', name: obj }, arguments: [] });
    }

    const node = { type: 'Identifier', name: obj };
    if (!ifIdentifierErrors(scope, node)) return generate(scope, node);
  }

  // undefined here, the callee's generateThis lazily falls back to globalThis
  return valUndefined();
};

const isEmptyNode = x => x && (x.type === 'EmptyStatement' || (x.type === 'BlockStatement' && x.body.length === 0));
const getLastNode = body => {
  let offset = 1, node = body[body.length - offset];
  while (isEmptyNode(node)) node = body[body.length - ++offset];

  return node ?? { type: 'EmptyStatement' };
};

const makeArrayFromValues = (scope, values) => {
  const capacity = Math.max(values.length, 2);
  const pointer = reuse(scope, Alloc(Const(T.i32, 16 + capacity * 8), TYPES.array));
  stmt(scope, LenSet(pointer, Const(T.i32, 0)));
  stmt(scope, Store('u32', pointer, 4, Bin('+', T.u32, pointer, Const(T.u32, 16))));
  stmt(scope, Store('i32', pointer, 8, Const(T.i32, capacity)));
  stmt(scope, Store('i32', pointer, 12, Const(T.i32, 0)));
  let collected = false;
  for (let i = 0; i < values.length; i++) {
    collected ||= mayCollect(values[i]);
    stmt(scope, ArrSet(pointer, Const(T.u32, i), values[i], collected));
  }
  stmt(scope, LenSet(pointer, Const(T.i32, values.length)));
  typeUsed(scope, TYPES.array);
  return valOf(pointer, TYPES.array);
};

// positional args for a direct call: walk the callee's params, filling hidden params
// (#callee/#env/#newtarget/#this/#allargs/#rest) and the already-evaluated user args
const buildDirectArgs = (scope, decl, func, userArgs, newTargetVal, thisVal, envVal = null) => {
  const out = [];
  let ui = 0;
  for (const p of func.params) {
    switch (p.name) {
      case '#callee': out.push(func === scope && scope.selfAware ? Local('#callee', T.jsval) : materializeFunctionValue(scope, func, false)); break;
      case '#env': out.push(JvPtr(envVal ?? currentClosureEnv(scope))); break;
      case '#newtarget': out.push(newTargetVal ?? valUndefined()); break;
      case '#this': out.push(coerceValue(thisVal ?? createThisArg(scope, decl), p.type)); break;
      case '#allargs': out.push(makeArrayFromValues(scope, userArgs)); break;
      case '#rest': out.push(makeArrayFromValues(scope, userArgs.slice(ui))); break;
      default: {
        const arg = userArgs[ui++] ?? valUndefined();
        out.push(coerceValue(arg, p.type));
      }
    }
  }
  return out;
};

// runtime check: can this jsval hold a GC reference? (not undefined/number/boolean)
const canReferenceCheck = (scope, v) => {
  const t = reuse(scope, JvType(v));
  return Bin('&&', T.i32,
    Bin('&&', T.i32,
      Bin('!=', T.i32, t, Const(T.i32, TYPES.undefined)),
      Bin('!=', T.i32, t, Const(T.i32, TYPES.number))),
    Bin('!=', T.i32, t, Const(T.i32, TYPES.boolean)));
};

const generateIRIntrinsic = (scope, op, args) => {
  const a = i => {
    const v = knownValue(args[i]);
    return v !== unknownValue && typeof v === 'number' ? Const(Number.isInteger(v) ? T.i32 : T.f64, v) : generate(scope, args[i]);
  };
  const rawPtr = v => nType(v) === T.ptr || nType(v) === T.u32 || nType(v) === T.i32 ? v : JvPtr(v);
  const rawI32 = v => nType(v) === T.i32 ? v : Convert(T.i32, numValue(v), CONVERT_SIGNED);
  const rawFor = (ctype, v) => ctype === 'jsval' ? (nType(v) === T.jsval ? v : valNumber(v))
    : ctype === 'f64' || ctype === 'f32' ? numValue(v)
    : ctype === 'u64' || ctype === 'i64' ? (nType(v) === T.i64 || nType(v) === T.u64 ? v : Convert(T.i64, numValue(v), ctype === 'i64' ? CONVERT_SIGNED : 0))
    : Convert(T.i32, numValue(v), ctype[0] === 'i' ? CONVERT_SIGNED : 0);
  let m;
  if (m = /^(load|store)(Un)?(\w+)$/.exec(op)) {
    const ct = m[3] === 'Jv' ? 'jsval' : m[3].toLowerCase();
    const unaligned = m[2] != null;
    const off = args[1] == null ? 0 : knownValue(args[1]);
    if (typeof off !== 'number') throw new Error(`Porffor.IR.${op}: offset must be a compile-time constant`);
    if (m[1] === 'load') return Load(ct, rawPtr(a(0)), off, unaligned);
    const ptr = rawPtr(a(0));
    const value = rawFor(ct, a(2));
    const out = Store(ct, ptr, off, value, unaligned);
    return out;
  }
  if (op === 'bitsToF32') return Un(op, T.f64, rawI32(a(0)));
  if (op === 'f32ToBits') return Un(op, T.i32, numValue(a(0)));
  if (op === 'copy') return MemCopy(rawPtr(a(0)), rawPtr(a(1)), rawI32(a(2)));
  if (op === 'fill') return MemFill(rawPtr(a(0)), rawI32(a(1)), rawI32(a(2)));
  if (op === 'ptr')  return JvPtr(generate(scope, args[0]));
  if (op === 'gcBarrier') return GcBarrier(rawPtr(a(0)), rawI32(a(1)));
  if (op === 'gcBarrierValue') {
    const known = knownType(scope, getNodeType(scope, args[2]));
    if (known === TYPES.number || known === TYPES.boolean || known === TYPES.undefined) return null;
    const ptr = rawPtr(a(0));
    const type = rawI32(a(1));
    if (known != null) return GcBarrier(ptr, type);
    const value = a(2);
    const jv = nType(value) === T.jsval ? value : valNumber(value);
    return If(canReferenceCheck(scope, jv), [ GcBarrier(ptr, type) ]);
  }
  throw new Error(`unknown Porffor.IR.${op}`);
};

const generateMallocIntrinsic = (scope, args, typeId = 0) => {
  const bytes = args.length === 0 ? Const(T.i32, pageSize) : generate(scope, args[0]);
  return Alloc(nType(bytes) === T.i32 ? bytes : Convert(T.i32, nType(bytes) === T.jsval ? JvNum(bytes) : bytes, CONVERT_SIGNED), typeId);
};

// hack: depd's wrapfunction builds its param list only for .length, so drop it (length 0)
const depdWrapperBody = (scope, node) => {
  const parts = [];
  const flatten = x => x.type === 'BinaryExpression' && x.operator === '+' ? (flatten(x.left), flatten(x.right)) : parts.push(x);
  flatten(node);
  const values = parts.map(x => knownValue(x));
  const hole = values.indexOf(unknownValue);
  if (hole === -1 || parts[hole].type !== 'Identifier' || values.some((x, i) => i !== hole && typeof x !== 'string')) return unknownValue;
  const before = values.slice(0, hole).join(''), after = values.slice(hole + 1).join('');
  return before === '"use strict"\nreturn function (' && after === ') {log.call(deprecate, message, site)\nreturn fn.apply(this, arguments)\n}' ? before + after : unknownValue;
};

// Object.defineProperty(o, 'k', { value: v, … }) and Object.defineProperties(o, { k: { … }, … }) with literals for
// descriptors: [ key, value, flags | which were given << 4 ] of each, null when any is something else
const literalDefs = (name, args) => {
  if (args.some(x => x.type === 'SpreadElement')) return null;
  const isKey = k => typeof k === 'string' && /^[A-Za-z_$][\w$]*$/.test(k) && k !== '__proto__';
  const props = o => {
    if (o?.type !== 'ObjectExpression' || !o.properties.every(p => p.type === 'Property' && p.kind === 'init' && !p.computed && !p.method)) return null;
    const out = o.properties.map(p => [ p.key.name ?? p.key.value, p.value ]);
    return out.every(([ k ]) => isKey(k)) && new Set(out.map(([ k ]) => k)).size === out.length ? out : null;
  };
  const bits = { configurable: 0b0010, enumerable: 0b0100, writable: 0b1000 };
  const one = (key, o) => {
    let how = 0, value = null;
    for (const [ k, v ] of props(o) ?? []) {
      if (k === 'value') {
        // a function is named after the key
        if ((isFuncType(v.type) || v.type === 'ClassExpression') && !v.id) return null;
        value = v;
      } else if (bits[k] && v.type === 'Literal' && typeof v.value === 'boolean') how |= bits[k] << 4 | (v.value ? bits[k] : 0);
        else return null;
    }
    return value && [ key, value, how ];
  };
  const defs = name === '__Object_defineProperty' ? args.length === 3 && args[1].type === 'Literal' && isKey(args[1].value) ? [ one(args[1].value, args[2]) ] : null
    : args.length === 2 ? props(args[1])?.map(([ k, v ]) => one(k, v)) : null;
  return defs?.length && defs.every(Boolean) ? defs : null;
};

const generateCall = (scope, decl, valueUnused = false) => {
  if (decl.type === 'NewExpression') decl._new = true;

  let name = decl.callee.name;

  // opt: virtualize IIFEs -> call the generated func by name
  let iifeEnv = null, iifeFunc = null;
  if (decl.callee.type === 'FunctionExpression' || decl.callee.type === 'ArrowFunctionExpression') {
    [ iifeFunc ] = generateFunc(scope, decl.callee, true);
    name = iifeFunc.name;
    if (getClosureSnapshotCaptureNames(iifeFunc).length > 0) iifeEnv = closureEnvFor(scope, iifeFunc);
  }

  if (name?.startsWith('__Porffor_IR_')) {
    if (Prefs.safe) throw new Error('Porffor.IR is not allowed in --safe');
    return generateIRIntrinsic(scope, name.slice(13), decl.arguments);
  }
  if (name === '__Porffor_malloc') return generateMallocIntrinsic(scope, decl.arguments, decl._porfMallocType ?? 0);

  // literal-key generic gets in builtins are member reads too, except constructor (would pull in every used constructor)
  if (globalThis.precompile && (name === '__Porffor_object_get' || name === '__Porffor_regex_getData')) {
    const key = decl.arguments[1];
    if (key?.type === 'Literal' && typeof key.value === 'string' && key.value !== 'constructor') (scope.memberReads ??= new Set()).add(key.value);
  }

  // Number() of nothing is 0, of undefined NaN
  if (decl.callee.name === 'Number' && !decl.callee._resolvedVariable && decl.arguments.length === 0) decl = { ...decl, arguments: [ { type: 'Literal', value: 0 } ] };

  if ((name === '__Object_defineProperty' || name === '__Object_defineProperties') && !decl._new && !decl.optional && !globalThis.precompile && !runsOnce(scope) && !process.env.PORF_NO_DEFINE_AT) {
    const defs = literalDefs(name, decl.arguments);
    if (defs) {
      const obj = reuse(scope, generate(scope, decl.arguments[0]));
      const vals = defs.map(([ , v ]) => reuse(scope, generate(scope, v)));
      defs.forEach(([ key, , how ], i) => exprStmt(scope, builtinCall(scope, '__Porffor_object_defineAt', [ obj, JvPtr(generate(scope, { type: 'Literal', value: key })), vals[i], Const(T.i32, how), icSlot(scope) ])));
      return obj;
    }
  }

  // inline Math.imul of two numbers
  if (name === '__Math_imul' && !decl._new && decl.arguments.length === 2 && decl.arguments.every(x => x.type !== 'SpreadElement' && knownType(scope, getNodeType(scope, x)) === TYPES.number)) {
    const [ a, b ] = generateArgs(scope, decl.arguments).map(x => toUint32(scope, numValue(x)));
    return Box(Convert(T.f64, Convert(T.i32, Bin('*', T.u32, a, b), CONVERT_RANGE_KNOWN | CONVERT_SIGNED), CONVERT_SIGNED), Const(T.i32, TYPES.number));
  }

  // JSON.parse only compiles its reviver path when a reviver can be passed
  if (name === '__JSON_parse' && !globalThis.precompile && (decl.arguments.length > 1 || decl.arguments.some(x => x.type === 'SpreadElement'))) includeBuiltin(scope, '__Porffor_json_reviverUsed');

  if (name?.startsWith('__Porffor_coroutine_'))
    return Call(name, decl.arguments.map(a => generate(scope, a)),
      name === '__Porffor_coroutine_value' || name === '__Porffor_coroutine_callee' ? T.jsval : name === '__Porffor_coroutine_setRaw' ? T.none : T.i32);

  // eval('known/literal string') -> inline the parsed program
  if (!decl._funcIdx && !decl._new && (name === 'eval' || (decl.callee.type === 'SequenceExpression' && decl.callee.expressions.at(-1)?.name === 'eval'))) {
    // semantic parsed sources it knows
    if (decl._evalParsed || decl._evalSyntaxError) {
      if (decl._evalSyntaxError) return internalThrow(scope, 'SyntaxError', decl._evalSyntaxError);
      const parsed = decl._evalParsed;

      if (decl._indirectEval || decl.callee.type === 'SequenceExpression' || decl.optional) {
        // indirect eval: a separate func + scope
        const [ func ] = generateFunc({}, { type: 'ArrowFunctionExpression', body: parsed, expression: true, _noClosureEnv: true, _evalBody: true }, true);
        func.generate();
        return Call(func.index, [], func.retType);
      }

      const oldInEval = scope.inEval;
      scope.inEval = '#completion' + uniqId(scope);
      setCompletion(scope, valUndefined());
      const out = generate(scope, parsed);
      scope.inEval = oldInEval;
      return out;
    }
  }

  // new Function with compile-time-known strings compiles right here
  if (!decl._funcIdx && name === 'Function') {
    const knowns = decl.arguments.map(x => knownValue(x));
    if (knowns.at(-1) === unknownValue) knowns[knowns.length - 1] = depdWrapperBody(scope, decl.arguments.at(-1));
    if (knowns.every(x => x !== unknownValue)) {
      const code = knowns.length ? String(knowns[knowns.length - 1]) : '';
      const fnArgs = knowns.slice(0, -1).map(x => String(x));
      let parsed;
      try {
        parsed = semantic(objectHack(parse(`(function(${fnArgs.join(',')}){${code}})`)), decl._semanticScopes);
      } catch (e) {
        if (e.name === 'SyntaxError') return internalThrow(scope, 'SyntaxError', e.message);
        throw e;
      }
      const fn = parsed.body[0].expression;
      fn.strict = false;
      fn._jsName = 'anonymous';
      return generate(scope, fn);
    }
  }

  // split __X_prototype_method into method name + target
  let protoName, target;
  if (!decl._new && name && name.startsWith('__')) {
    const spl = name.slice(2).split('_');
    protoName = spl[spl.length - 1];
    target = { ...decl.callee };
    target.name = spl.slice(0, -1).join('_');

    if (builtinFuncs['__' + target.name + '_' + protoName]) protoName = null;
    else if (lookupName(scope, target.name)[0] == null && !(target.name in builtinFuncs)) {
      if (lookupName(scope, '__' + target.name)[0] != null || builtinFuncs['__' + target.name]) target.name = '__' + target.name;
      else protoName = null;
    }
  }

  const member = decl.callee;
  if (!decl._new && !name && member.type === 'MemberExpression' && member.object.type !== 'Super' && member.property.type !== 'PrivateIdentifier') {
    protoName = member.computed ? null : member.property.name;
    target = member.object;
  }

  // super.method(): the receiver is this, not the home object's prototype, so no builtin dispatch on it
  if (protoName && target && target.type !== 'Super') {
    const targetKnownType = knownType(scope, getNodeType(scope, target));

    const builtinProtoCands = builtinPrototypeFuncs.get(protoName) ?? [];
    if (!globalThis.precompile && mayBeIterator(targetKnownType)) iteratorDemands.add(protoName);
    if (!decl._protoInternalCall && builtinProtoCands.length > 0) {
      const targetVal = generate(scope, target);
      const runs = decl.arguments.some(runsCode), spreads = decl.arguments.some(x => x.type === 'SpreadElement');
      const targetTmp = reuseNamed(scope, runs && !unwrittenIn(target, decl.arguments[0].start, decl.arguments.at(-1).end) ? snapshot(scope, targetVal) : targetVal);
      const targetIdent = { type: 'Identifier', name: targetTmp[N_A] };

      let calleeMember = decl.callee.type === 'MemberExpression' ? decl.callee : null;
      if (calleeMember?.optional) {
        emitIf(scope, nullish(scope, targetTmp, targetKnownType), () => {
          assign(scope, scope.chainRes, valUndefined());
          stmt(scope, Break(scope.chainLabel));
        });
        calleeMember = { ...calleeMember, optional: false };
      }

      // look the method up before running the arguments, builtins cannot tell if it is replaced
      if (decl.optional && (runs || spreads || globalThis.precompile) && targetKnownType == null && calleeMember) return generate(scope, { ...decl, callee: { ...calleeMember, object: targetIdent }, _protoInternalCall: true });

      // don't duplicate arguments in typeSwitch
      const once = targetKnownType == null && runs && !spreads;
      if (calleeMember && targetKnownType == null && (spreads ? !decl._sharedDispatch : runs)) emitIf(scope, nullish(scope, targetTmp), () => internalThrow(scope, 'TypeError', propertyErrorMessage('read', 'null or undefined', calleeMember)));
      const argIdent = (value, type) => ({ type: 'Identifier', name: reuseNamed(scope, value)[N_A], _type: type });
      const args = once ? generateArgs(scope, decl.arguments).map((x, i) => argIdent(nType(x) === T.f64 ? x : coerceValue(x, T.jsval), getNodeType(scope, decl.arguments[i])))
        : decl.arguments.map(x => isFuncType(x.type) ? argIdent(generate(scope, x), TYPES.function) : x);

      // charCodeAt of a byte string at a number index in range reads the byte inline
      const byteAt = protoName === 'charCodeAt' && args.length === 1 && args[0].type !== 'SpreadElement' && !decl.optional && !decl._sharedDispatch &&
        (targetKnownType == null || targetKnownType === TYPES.bytestring) && !objectHackAssigned.has('__ByteString_prototype_charCodeAt')
        ? generate(scope, args[0]) : null;
      // worked out from integers it stays one, unless it may be -0: a method of the program's own could tell
      const byteKey = byteAt && neverMinusZero(numValue(byteAt)) ? reuseKey(scope, byteAt) : null, byteName = byteAt && reuseNamed(scope, byteKey ?? byteAt);
      if (byteAt) args[0] = { type: 'Identifier', name: byteName[N_A] };

      // the target is already evaluated (targetTmp), so the generic call must not evaluate it again
      const fallbackCall = !calleeMember ? { ...decl, _protoInternalCall: true }
        : { ...decl, callee: { ...calleeMember, object: targetIdent }, arguments: args, _protoInternalCall: true };

      const protoBC = {};
      let typedArrayCall;
      for (const x of builtinProtoCands) {
        // a builtin method the program overwrites is looked up dynamically
        if (objectHackAssigned.has(x)) continue;

        const owner = protoOwnerOf(x);
        // f.call(t, ...args) without a rest array or a Function.prototype.call frame
        const builtinCallNode = x === '__Function_prototype_call' && !args.some(a => a?.type === 'SpreadElement') ? {
          type: 'CallExpression',
          optional: decl.optional,
          callee: targetIdent,
          arguments: args.slice(1),
          _thisArg: args[0] ?? DEFAULT_VALUE
        } : {
          type: 'CallExpression',
          optional: decl.optional,
          // a statement arr.splice(a, b): no result and no items, so no arrays for them (PORF_NO_SPLICE_DROP)
          callee: { type: 'Identifier', name: x === '__Array_prototype_splice' && valueUnused && !globalThis.precompile && !process.env.PORF_NO_SPLICE_DROP && args.length === 2 && !args.some(a => a?.type === 'SpreadElement') && !decl.optional ? '__Porffor_array_spliceDrop' : x },
          arguments: args,
          _thisArg: targetIdent,
          _protoInternalCall: true,
          _sharedDispatch: decl._sharedDispatch
        };
        // every receiver but a primitive can shadow its methods: by a subclass's or by one set on itself
        const shadowable = calleeMember && !globalThis.precompile && definedKeys.has(protoName);
        // an own property is in the receiver's underlying object: asked for only when some value of its type has one
        // (a bit a type, read in place), where the call that looks the receiver up was 0.8% of birds' frame, for
        // map.get(k) and set.has(x) in a program whose classes have a get or a has
        const shadowed = () => {
          const res = tmp(scope, T.jsval);
          emitIf(scope, owner === 'Array' ? Bin('!=', T.i32, Bin('&', T.i32, Load('i32', JvPtr(targetTmp), 12), Const(T.i32, -8)), Const(T.i32, 0)) : Bin('&&', T.i32, Call('porf_type_has_underlying', [ JvType(targetTmp) ], T.i32),
            JvTruthy(builtinCall(scope, '__Porffor_object_underlyingIfAny', [ targetTmp ]))),
            () => assign(scope, res, coerceValue(generate(scope, fallbackCall), T.jsval)),
            () => assign(scope, res, coerceValue(generate(scope, builtinCallNode), T.jsval)));
          return res;
        };
        let call = shadowable && !primitiveOwners.has(owner) ? shadowed : () => generate(scope, builtinCallNode);
        // arr.push(x), arr.pop(), arr.shift() on an array with no own properties: in place (PORF_NO_PUSH_INLINE)
        const inPlace = !globalThis.precompile && !process.env.PORF_NO_PUSH_INLINE && !decl.optional && !args.some(a => a?.type === 'SpreadElement') &&
          ((x === '__Array_prototype_push' && args.length === 1) || ((x === '__Array_prototype_pop' || x === '__Array_prototype_shift') && args.length === 0)) ? (slow => () => {
          const res = tmp(scope, T.jsval);
          const arr = JvPtr(targetTmp);
          const plain = Bin('==', T.i32, Bin('&', T.i32, Load('i32', arr, 12), Const(T.i32, -8)), Const(T.i32, 0));
          if (x === '__Array_prototype_push') {
            const v = reuseNamed(scope, coerceValue(generate(scope, args[0]), T.jsval));
            emitIf(scope, Bin('&&', T.i32, plain, Un('!', T.i32, builtinCall(scope, '__Porffor_object_indexKeysUsed', []))),
              () => assign(scope, res, Call('porf_arr_push', [ arr, v ], T.jsval)),
              () => assign(scope, res, coerceValue(generate(scope, { ...shadowable ? fallbackCall : builtinCallNode, arguments: [ identNode(v[N_A]) ] }), T.jsval)));
          } else if (x === '__Array_prototype_shift') {
            // holes move as they are while no prototype has an index
            emitIf(scope, Bin('&&', T.i32, Call('porf_arr_shift_ok', [ arr ], T.i32), Un('!', T.i32, builtinCall(scope, '__Porffor_object_indexKeysUsed', []))),
              () => assign(scope, res, Call('porf_arr_shift_in', [ arr ], T.jsval)),
              () => assign(scope, res, coerceValue(slow(), T.jsval)));
          } else {
            emitIf(scope, Bin('&&', T.i32, plain, Call('porf_arr_pop_ok', [ arr ], T.i32)),
              () => assign(scope, res, Call('porf_arr_pop_in', [ arr ], T.jsval)),
              () => assign(scope, res, coerceValue(slow(), T.jsval)));
          }
          return res;
        })(call) : null;
        if (inPlace) call = inPlace;
        // f.call(t, ...args) on a function: called with those arguments, no array made for them (PORF_NO_CALL_INLINE)
        if (x === '__Function_prototype_call' && !globalThis.precompile && !process.env.PORF_NO_CALL_INLINE && !decl.optional && !decl._new &&
          args.length >= 1 && args.length <= 7 && !args.some(a => a?.type === 'SpreadElement'))
          call = () => {
            const vals = args.map(a => reuse(scope, coerceValue(generate(scope, a), T.jsval)));
            return CallDynamic(targetTmp, vals[0], vals.slice(1), null, null);
          };

        if (owner === 'TypedArray') {
          typedArrayCall = call;
          continue;
        }

        const t = protoOwnerTypes(owner)[0];
        if (t == null) continue;
        // own props win over Object.prototype methods
        if (t === TYPES.object) {
          includeBuiltin(scope, x);
          continue;
        }
        protoBC[t] = call;
        if (shadowable && primObjAlias[t] && t !== TYPES.bytestring) protoBC[primObjAlias[t]] = shadowed;
      }

      aliasPrimObjsBC(protoBC);

      const dispatch = () => {
        // dispatch on an unknown receiver is shared per method and argument count
        if (targetKnownType == null && calleeMember && !calleeMember.computed && !decl.optional && !decl._sharedDispatch && !globalThis.precompile && (spreads || Object.keys(protoBC).length > 1)) {
          if (spreads) {
            const func = sharedFunc(`((r, a) => r.${protoName}(...a))`);
            return Call(func.index, [ targetTmp, generate(scope, { type: 'ArrayExpression', elements: args, _doNotMarkTypeUsed: true }) ], func.retType);
          }
          const params = decl.arguments.map((_, i) => 'a' + i);
          const func = sharedFunc(`((${[ 'r', ...params ].join(', ')}) => r.${protoName}(${params.join(', ')}))`);
          // a plain object is none of the builtin owners (their types are their own), so its call is the generic one:
          // made here, with this site's read cache, not the shared function's, which every site of the name shares
          // (v.set(), v.add() on three.js's vectors went through Map's and Set's dispatch, polymorphic over all shapes)
          const out = tmp(scope, T.jsval);
          emitIf(scope, Bin('==', T.i32, JvType(targetTmp), Const(T.i32, TYPES.object)),
            () => assign(scope, out, coerceValue(generate(scope, fallbackCall), T.jsval)),
            () => assign(scope, out, Call(func.index, [ targetTmp, ...generateArgs(scope, args).map(x => coerceValue(x, T.jsval)) ], func.retType)));
          return out;
        }

        const entries = Object.keys(protoBC).map(x => [ +x, protoBC[x] ]).sort((a, b) => a[0] - b[0]);
        if (typedArrayCall) entries.push([ TYPED_ARRAY_TYPES, typedArrayCall ]);
        entries.push([ 'default', () => Prefs.neverFallbackBuiltinProto && !decl.optional
          ? internalThrow(scope, 'TypeError', `'${protoName}' proto func tried to be called on a type without an impl`)
          : generate(scope, fallbackCall) ]);

        return typeSwitch(scope, JvType(targetTmp), targetKnownType, entries);
      };
      if (!byteAt) return dispatch();

      const at = byteKey ? byteKey[N_A][N_B] : numValue(byteName);
      let inRange = byteKey ? Bin('<', T.u64, Convert(T.u64, at, 0), Convert(T.u64, Convert(T.u32, LenGet(JvPtr(targetTmp)), 0), 0))
        : Bin('&&', T.i32, Bin('>=', T.f64, at, Const(T.f64, 0)), Bin('<', T.f64, at, Convert(T.f64, LenGet(JvPtr(targetTmp)))));
      if (!byteKey && !isRawNum(byteName)) inRange = Bin('&&', T.i32, JvIsNum(byteName), inRange);
      const out = tmp(scope, T.jsval);
      emitIf(scope, Bin('&&', T.i32, Bin('==', T.i32, JvType(targetTmp), Const(T.i32, TYPES.bytestring)), inRange),
        () => assign(scope, out, valNumber(Convert(T.f64, Load('u8', Bin('+', T.u32, JvPtr(targetTmp), Convert(T.u32, at, byteKey ? 0 : CONVERT_RANGE_KNOWN)), 4)))),
        () => assign(scope, out, coerceValue(dispatch(), T.jsval)));
      return out;
    }
  }

  const hasSpread = decl.arguments.some(x => x?.type === 'SpreadElement');
  // spread args go in one array, built after the callee
  const spreadArgs = () => !hasSpread ? null : decl._sharedDispatch ? generate(scope, decl.arguments[0].argument)
    : generate(scope, { type: 'ArrayExpression', elements: decl.arguments, _doNotMarkTypeUsed: true });
  const userArgs = hasSpread ? [] : decl.arguments;

  // super(): construct with the parent, field initializers follow the marker
  if (decl.callee.type === 'Super') {
    const superCtor = reuse(scope, decl.callee._home ? generateSuper(scope, decl.callee) : generate(scope, scope.ast._superClassExpr));
    const spreadArr = spreadArgs();
    const argVals = generateArgs(scope, userArgs);
    emitIf(scope, JvFalsy(builtinCall(scope, '__ecma262_IsConstructor', [ superCtor ])),
      () => internalThrow(scope, 'TypeError', 'Super constructor is not a constructor'));
    const newTarget = reuse(scope, generate(scope, decl.callee._newTarget ?? { type: 'MetaProperty', meta: { name: 'new' }, property: { name: 'target' } }));

    // arrows have no preallocated this, the parent gets a fresh one from new.target
    let thisArg = Local('#this', T.jsval);
    if (!scope.subclass) {
      thisArg = reuse(scope, builtinCall(scope, '__Porffor_object_new', [ Const(T.i32, 4) ]));
      exprStmt(scope, builtinCall(scope, '__Porffor_object_setPrototypeFromConstructor', [ thisArg, newTarget ]));
    }

    const res = reuseNamed(scope, CallDynamic(superCtor, thisArg, argVals, newTarget, spreadArr));
    const binding = scope.subclass ? scope.ast._thisBinding && identNode(scope.ast._thisBinding.name) : decl.callee._this._derivedThis;
    if (binding) {
      emitIf(scope, Bin('!=', T.i32, JvType(generate(scope, binding)), Const(T.i32, TYPES.undefined)),
        () => internalThrow(scope, 'ReferenceError', 'Super constructor may only be called once'));
      genStmt(scope, { type: 'AssignmentExpression', operator: '=', left: binding, right: identNode(res[N_A]) });
    }

    if (scope.constr && scope.subclass && !globalThis.precompile) {
      const thisRef = Local('#this', T.jsval);
      const t = reuse(scope, JvType(res));
      emitIf(scope, Bin('&&', T.i32, jvIsObject(res, t), Un('!', T.i32, Eq(true, res, thisRef))), () => {
        const sup = reuseNamed(scope, superCtor);
        const parentProto = generate(scope, getObjProp({ type: 'Identifier', name: sup[N_A] }, 'prototype'));
        const builtinInstance = Bin('&&', T.i32, Bin('&&', T.i32, Bin('!=', T.i32, t, Const(T.i32, TYPES.object)), Bin('!=', T.i32, t, Const(T.i32, TYPES.function))), Bin('!=', T.i32, t, Const(T.i32, TYPES.proxy)));
        emitIf(scope, Bin('||', T.i32, builtinInstance, Eq(true, builtinCall(scope, '__Object_getPrototypeOf', [ res ]), parentProto)), () =>
          exprStmt(scope, builtinCall(scope, '__Object_setPrototypeOf', [ res, builtinCall(scope, '__Object_getPrototypeOf', [ thisRef ]) ])));
        stmt(scope, Assign(thisRef, res));
      });
    }
    if (scope.subclass && hasClosureOwnEnv(scope) && scope.closureOwnThis) mirrorToClosureEnv(scope, '#this', { type: 'ThisExpression' });

    stmt(scope, CLASS_FIELD_INIT_MARKER);
    return res;
  }

  // a builtin with a form for the call site, unless the program put its own function there
  if (name && Object.hasOwn(InlineCalls, name) && name in builtinFuncs && !decl._new && !decl.optional && !decl._funcIdx && !decl.callee._resolvedVariable && !objectHackAssigned.has(name)) {
    const inlined = InlineCalls[name](scope, decl, { generate, numValue, valNumber, snapshot, toUint32 });
    if (inlined) return inlined;
  }

  if (name && name in builtinFuncs && builtinFuncs[name].comptime && !decl._noComptime) {
    return builtinFuncs[name].comptime(scope, decl, { generate, getNodeType, knownType, makeString, printStaticStr, createThisArg, exprStmt });
  }

  // resolve the callee to a known user func for a direct call
  let func, directCallEnv = iifeEnv, isBuiltin = false;
  if (decl._funcIdx) func = funcByIndex(decl._funcIdx);
  else {
    const isBuiltinMember = decl.callee._builtinMember && name in builtinFuncs;
    const [ variable, isGlobal ] = decl.callee.type === 'Identifier' && !isBuiltinMember ? lookupName(scope, name) : [];
    // a function bound in an enclosing function is nearer than a global of the same (#N) name
    const isLocal = variable != null && !(isGlobal && hasScopedNamedFunction(scope, name));
    const closureBacked = decl.callee.type === 'Identifier' && (decl.callee._closureFunc || scope.closureCaptures?.[name] || (!decl.callee._skipClosureOwnLocals && scope.closureOwnLocals?.[name]));
    const binding = decl.callee._resolvedVariable?.node ?? scope.closureCaptures?.[name]?.node ?? scope.closureOwnLocals?.[name]?.node;
    if (!isBuiltinMember && closureBacked && name && isFuncType(binding?.type) && directCallOnlyRefs(binding)) {
      func = resolveNamedFunction(scope, name);
      // per-iteration snapshot envs can't be recomputed from the caller's env
      if (getPerIterationClosureCaptureNames(func).length > 0) func = null;
      const owner = decl.callee._closureFunc ?? scope.closureCaptures?.[name]?.func;
      // a fully elided env chain leaves the caller envless; the callee then only has
      // elided captures itself, so it never reads the env
      if (func?.closureAware && owner && (hasClosureOwnEnv(scope) || scope.closureAware)) directCallEnv = generate(scope, closureEnvNode(scope, undefined, owner));
    }
    if (isBuiltinMember) {
      isBuiltin = true;
    } else if (!func && !isLocal && !closureBacked && name) {
      func = resolveNamedFunction(scope, name) ?? globalFuncByName(scope, name);
      if (decl.callee.start != null && !decl.callee._resolvedBinding && !globalThis.precompile && expressionNamed(func)) func = null;
      if (getClosureSnapshotCaptureNames(func).length > 0) directCallEnv = closureEnvFor(scope, func);
      if (!func && name in builtinFuncs) isBuiltin = true;
    }
    if (!func && !isBuiltin && !isLocal && !closureBacked && scope.name === name) func = scope;
    // a named iife's name can resolve to another function of that name
    if (iifeFunc && func) {
      func = iifeFunc;
      directCallEnv = iifeEnv;
    }
  }

  if (isBuiltin && !hasSpread) {
    const f = includeBuiltin(scope, name);
    const argv = generateArgs(scope, userArgs);
    if (decl._new && f.constr === false) return internalThrow(scope, 'TypeError', `${unhackName(name)} is not a constructor`);
    const newTargetVal = decl._new ? materializeFunctionValue(scope, f, false) : null;
    return Call(f.index, buildDirectArgs(scope, decl, f, argv, newTargetVal, decl._thisArg ? reuse(scope, generate(scope, decl._thisArg)) : null), f.retType ?? T.jsval);
  }

  if (func && !hasSpread) {
    // a late body is generated after everything else, so it can see every module's declarations
    if (func.ast?._lateBody) func.referenced = true;
      else func.generate?.();
    if (!decl._new) func.onlyNew = false;

    coroTypeUsed(func);

    // evaluate every arg left-to-right up front, before #this creation (C doesn't order
    // call args), args beyond the callee's arity still run
    const argv = generateArgs(scope, userArgs);
    if (decl._new && func.constr === false) return internalThrow(scope, 'TypeError', `${unhackName(name)} is not a constructor`);
    const newTargetVal = decl._new ? materializeFunctionValue(scope, func, false) : null;
    const args = buildDirectArgs(scope, decl, func, argv, newTargetVal, decl._thisArg ? reuse(scope, generate(scope, decl._thisArg)) : null, directCallEnv);
    const call = Call(func.index, args, func.retType ?? T.jsval);
    if (func.async || func.generator) call[N_C] = argv;
    return call;
  }

  // f(...x), f known and taking a fixed number of arguments: an array's elements passed directly, as many as f takes
  // (reads past its end are undefined, as the spread array's would be); anything else spread into an array and called
  if (func && hasSpread && decl.arguments.length === 1 && !decl._new && !decl.optional && !globalThis.precompile &&
      !process.env.PORF_NO_SPREAD_DIRECT && !func.async && !func.generator && func.params &&
      !func.params.some(p => p.name === '#allargs' || p.name === '#rest')) {
    if (func.ast?._lateBody) func.referenced = true;
      else func.generate?.();
    func.onlyNew = false;
    coroTypeUsed(func);
    const src = reuseNamed(scope, generate(scope, decl.arguments[0].argument));
    const srcNode = () => identNode(src[N_A]);
    const arity = func.params.filter(p => !p.name.startsWith('#')).length;
    const argv = [];
    for (let i = 0; i < arity; i++) argv.push({ type: 'MemberExpression', object: srcNode(), property: { type: 'Literal', value: i }, computed: true, optional: false });
    const thisArg = decl._thisArg ? reuse(scope, generate(scope, decl._thisArg)) : null;
    // each side's reads and calls are made only on that side: a non-array's getters never run twice
    const res = tmp(scope, T.jsval, valUndefined());
    emitIf(scope, Bin('==', T.i32, JvType(src), Const(T.i32, TYPES.array)), () => {
      const vals = argv.map(x => reuse(scope, generate(scope, x)));
      assign(scope, res, coerceValue(Call(func.index, buildDirectArgs(scope, decl, func, vals, null, thisArg, directCallEnv), func.retType ?? T.jsval), T.jsval));
    }, () => {
      const spreadArr = generate(scope, { type: 'ArrayExpression', elements: [ { type: 'SpreadElement', argument: srcNode() } ], _doNotMarkTypeUsed: true });
      assign(scope, res, CallDynamic(generate(scope, decl.callee), coerceValue(thisArg ?? createThisArg(scope, decl), T.jsval), [], null, spreadArr));
    });
    return res;
  }

  let calleeVal, thisVal = null;
  const callee = decl.callee;
  if (!decl._new && callee.type === 'MemberExpression' && callee.object.type === 'Super') {
    thisVal = reuse(scope, generate(scope, callee.object._this));
    calleeVal = generateSuperMember(scope, callee, thisVal);
  } else if (!decl._new && callee.type === 'MemberExpression') {
    thisVal = reuseBefore(scope, generate(scope, callee.object), decl.arguments);
    // a method's read: its cache is checked inline on the prototype too (see icProtoHit)
    callee._methodRead = true;
    calleeVal = generateMember(scope, callee, thisVal);
  } else if (callee.type === 'ChainExpression' && callee.expression.type === 'MemberExpression') {
    // (a?.b)() still calls with a as this
    thisVal = tmp(scope, T.jsval);
    calleeVal = generateChain(scope, callee, member => {
      assign(scope, thisVal, coerceValue(generate(scope, member.object), T.jsval));
      return generateMember(scope, member, thisVal);
    });
  } else {
    calleeVal = generate(scope, decl.callee);
    if (!decl._new) thisVal = decl._thisArg ? reuse(scope, generate(scope, decl._thisArg)) : createThisArg(scope, decl);
  }
  calleeVal = reuseBefore(scope, calleeVal, decl.arguments);

  if (decl.optional) {
    emitIf(scope, nullish(scope, calleeVal), () => {
      assign(scope, scope.chainRes, valUndefined());
      stmt(scope, Break(scope.chainLabel));
    });
  }

  const spreadArr = spreadArgs();
  const argVals = generateArgs(scope, userArgs);

  if (decl._new) {
    emitIf(scope, JvFalsy(builtinCall(scope, '__ecma262_IsConstructor', [ calleeVal ])),
      () => internalThrow(scope, 'TypeError', `${Prefs.d ? exprText(callee) : 'value'} is not a constructor`));
    thisVal = decl._thisArg ? reuse(scope, generate(scope, decl._thisArg)) : createThisArg(scope, decl, calleeVal);
  } else if (Prefs.d) {
    emitIf(scope, Bin('!=', T.i32, JvType(calleeVal), Const(T.i32, TYPES.function)),
      () => internalThrow(scope, 'TypeError', `${exprText(callee)} is not a function`));
  }

  if (!spreadArr && !decl._new && callee.type === 'MemberExpression' && callee.object.type !== 'Super') {
    const direct = devirtualCall(scope, decl, callee, calleeVal, thisVal, argVals);
    if (direct) return direct;
  }
  return CallDynamic(calleeVal, coerceValue(thisVal, T.jsval), argVals, decl._new ? calleeVal : null, spreadArr);
};

// obj.m(...) where the program has one or two methods named m: the function index in the callee's record (its first
// word, what the dynamic call dispatches on) compared with each one's, and that function called directly on a match,
// with only the arguments it takes, else the dynamic call. A direct call skips the function table, the thunk and the
// six boxed argument slots, and lets C inline a small method in its unit. Only methods with no environment (a class
// mints a record per evaluation, so the index is the identity), not async or a generator
let methodFuncs, builtinMethodNames;
const builtinMethodName = name => {
  builtinMethodNames ??= new Set(Object.keys(builtinFuncs).map(x => /_prototype_([A-Za-z0-9_]+)$/.exec(x)?.[1]).filter(Boolean));
  return builtinMethodNames.has(name);
};
// the class (or object literal) whose method `this` is in here: through arrows, which keep their function's this
const thisOwner = scope => {
  let s = scope;
  while (s?.arrow && s.parentFunc) s = s.parentFunc;
  return s?.ast?._ownerClass ? s.ast : null;
};
const devirtualCall = (scope, decl, callee, calleeVal, thisVal, argVals) => {
  if (globalThis.precompile || decl._new || decl.optional || callee.computed || callee.property?.type !== 'Identifier') return null;
  const candidates = methodFuncs[callee.property.name];
  if (!candidates) return null;
  const direct = m => !hasClosureCaptures(m) && !m.closureAware && !m.selfAware && !m.async && !m.generator && !m.constr;
  // this.m(...) in a method of a class with an m of its own: that one first, the callee unless a subclass has another
  const owner = callee.object.type === 'ThisExpression' ? thisOwner(scope) : null;
  const own = owner ? candidates.filter(m => m.ast._ownerClass === owner._ownerClass && !m.ast._ownerStatic === !owner._ownerStatic && direct(m)) : [];
  // up to four for a name no builtin prototype has (update, emit), where a receiver is almost always one of them; two
  // for one it has (push, set), whose receivers are mostly builtins the guards cost a miss each. With more, or one
  // that cannot be called directly, only the class's own
  const usable = candidates.length <= (builtinMethodName(callee.property.name) ? 2 : 4) && candidates.every(direct)
    ? [ ...own, ...candidates.filter(m => !own.includes(m)) ] : own;
  if (usable.length === 0) return null;
  let call = CallDynamic(calleeVal, coerceValue(thisVal, T.jsval), argVals, null, null);
  for (let i = usable.length - 1; i >= 0; i--) {
    const m = usable[i];
    // generated by the passes over what is referenced (see useFunctionValue)
    m.referenced = true;
    const direct = coerceValue(Call(m.index, buildDirectArgs(scope, decl, m, argVals, null, thisVal), m.retType ?? T.jsval), T.jsval);
    // && in C: the record is read only for a function
    const hit = Bin('&&', T.i32, Bin('==', T.i32, JvType(calleeVal), Const(T.i32, TYPES.function)), Bin('==', T.u32, Load('u32', JvPtr(calleeVal), 0), FuncIdx(m.index)));
    call = Select(hit, direct, call);
  }
  return call;
};

// derived constructors have no this until super() returns
const derivedThis = (scope, binding) => {
  const value = reuse(scope, generate(scope, binding));
  emitIf(scope, Bin('==', T.i32, JvType(value), Const(T.i32, TYPES.undefined)),
    () => internalThrow(scope, 'ReferenceError', 'Must call super constructor before accessing this'));
  return value;
};

const generateThis = (scope, decl) => {
  // static initializers see the decorated class
  if (decl._classThis) return generate(scope, scope.overrideThis ?? decl._classThis);

  // arrows read the enclosing `this` out of the closure env
  if (decl._closureThisFunc) return generate(scope, closureEnvNode(scope, '#this', decl._closureThisFunc));

  if (scope.overrideThis) return generate(scope, scope.overrideThis);

  if (decl._derivedThis) return derivedThis(scope, decl._derivedThis);
  if (scope.ast?._thisBinding) return derivedThis(scope, identNode(scope.ast._thisBinding.name));

  // ordinary direct calls have a fixed receiver
  if (scope.directCallOnly) return scope.strict
    ? valUndefined()
    : generate(scope, { type: 'Identifier', name: 'globalThis' });

  if (moduleThis(scope)) return valUndefined();

  // a non-constructor, non-method function: `this` is globalThis
  if (!scope.constr && !scope.method) return generate(scope, { type: 'Identifier', name: 'globalThis' });

  // when `this` can't be globalThis, read #this directly
  if (
    (!globalThis.precompile && scope.strict) || // strict mode
    scope._onlyConstr || // inside func that is only constructed
    scope._noGlobalThis || // inside func known to never use globalThis
    decl._noGlobalThis // this generation known to not be globalThis
  ) return Local('#this', T.jsval);

  // defaulted once at entry
  if (scope.thisDefault) return Local('#this', T.jsval);
  const block = scope.body;
  const marker = scope.thisDefault = Symbol('this default');
  block.unshift(marker);
  onFinalize(() => {
    const i = block.indexOf(marker);
    if (i === -1) return;
    const thisv = Local('#this', T.jsval);
    block.splice(i, 1, ...(scope.onlyNew !== false && !scope.referenced ? [] : [
      If(JvNullish(thisv),
        [ Assign(thisv, generate(scope, { type: 'Identifier', name: 'globalThis' })) ],
        [ If(Un('!', T.i32, jvIsObject(thisv, JvType(thisv))), [ Assign(thisv, builtinCall(scope, '__ecma262_ToObject', [ thisv ])) ], null) ])
    ]));
  });
  return Local('#this', T.jsval);
};

// super's base is the prototype of the [[HomeObject]]
const generateSuper = (scope, decl) => builtinCall(scope, '__Object_getPrototypeOf', [
  generate(scope, decl._homeProto ? getObjProp(decl._home, 'prototype') : decl._home)
]);

// super[key] looks up from the base but getters see this
const generateSuperMember = (scope, decl, thisVal = reuse(scope, generate(scope, decl.object._this))) => {
  const key = reuse(scope, generate(scope, getProperty(decl)));
  return builtinCall(scope, '__Porffor_object_getWithReceiver', [ generate(scope, decl.object), key, thisVal ]);
};

// o.#x reads the name's WeakMap, throwing without the element
const privateGet = (scope, prop, obj) =>
  builtinCall(scope, prop._private.kind === 'accessor' ? '__Porffor_private_getAccessor' : '__Porffor_private_get', [ generate(scope, prop._map), obj ]);

const privateSet = (scope, prop, obj, value) => {
  const map = generate(scope, prop._map);
  if (prop._private.kind === 'method') return builtinCall(scope, '__Porffor_private_setMethod', [ map, obj ]);
  return builtinCall(scope, prop._private.kind === 'accessor' ? '__Porffor_private_setAccessor' : '__Porffor_private_set', [ map, obj, value ]);
};

const writeBinding = (scope, binding, value, type) => {
  // classes in field initializers are generated inside the constructor
  const global = binding._variable.func.type === 'Program';
  allocVar(scope, binding.name, global);
  setLocalWithType(scope, binding.name, global, value, false, type);
  if (scope.closureOwnLocals?.[binding.name]) mirrorToClosureEnv(scope, binding.name);
};

const DEFAULT_VALUE = { type: 'Identifier', name: 'undefined' };

const unhackName = name => {
  if (!name) return name;

  if (name.startsWith('__')) return name.slice(2).replaceAll('_', '.');
  return name.replace(/(?!^)#(m\w+|\d+)$/, '');
};

const knownType = (scope, type) => typeof type === 'number' ? type : null;

const typeUsed = (scope, x) => {
  // no BigInt value can exist then, so its type switch cases are dead
  if (x == null || (x === TYPES.bigint && !mayHaveBigInt)) return;
  usedTypes.add(x);
};

// one function for a dispatch many sites would otherwise inline, whose own body takes the inline path
let sharedFuncs;
// sites of new F(), each a pair in __Porffor_object_newProtoCached's cache
let newProtoSites = 0;
// siteParam: the function takes its caller's cache site after its arguments (see keyedSite)
const sharedFunc = (src, strict = true, siteParam = false) => {
  const cacheKey = (strict ? src : '#sloppy:' + src) + (siteParam ? '#site' : '');
  if (sharedFuncs.has(cacheKey)) return sharedFuncs.get(cacheKey);
  const fn = semantic(parse(src)).body[0].expression;
  fn._siteParam = siteParam;
  // named after its source: all are at offset 1 of theirs, and #anonymous_1, #anonymous_1_, ... in the order they
  // were made would rename the others whenever one came or went, in every unit that calls one
  let h = 0x811c9dc5;
  for (let k = 0; k < cacheKey.length; k++) h = Math.imul(h ^ cacheKey.charCodeAt(k), 16777619) >>> 0;
  fn.id = { type: 'Identifier', name: `#shared_${h.toString(36)}` };
  fn.body._sharedDispatch = true;
  fn.strict = strict;
  fn._noClosureEnv = true;
  const [ func ] = generateFunc({}, fn, true);
  func.generate();
  sharedFuncs.set(cacheKey, func);
  return func;
};

const collectAssign = (scope, res, target, value) => {
  const m = mark(scope);
  scope.blockStack.push(target);
  try {
    scope.locals[res[N_A]].pinned = true;
    assign(scope, res, typeof value === 'function' ? value() : value);
  } finally {
    scope.blockStack.pop();
  }
  release(scope, m);
};

// true once no cases are left
const finalizeTypeSwitch = rec => {
  if (rec.types === usedTypes.size) return false;
  rec.types = usedTypes.size;

  const { scope } = rec;
  const prevLabel = scope.chainLabel, prevRes = scope.chainRes, prevLoops = scope.loops;
  scope.chainLabel = rec.chainLabel;
  scope.chainRes = rec.chainRes;
  if (scope.topLevel) scope.loops = rec.loops;
  for (const slot of rec.pinned) slot.pinned = true;
  rec.pinned = [];
  rec.pending = rec.pending.filter(x => {
    if (x.typeIds && !globalThis.precompile && !usesAnyType(x.typeIds)) return true;
    collectAssign(scope, rec.res, x.body, x.value);
    return false;
  });
  scope.chainLabel = prevLabel;
  scope.chainRes = prevRes;
  if (scope.topLevel) scope.loops = prevLoops;
  return rec.pending.length === 0;
};

const typeSwitch = (scope, subject, staticType, bc, fallthrough = false) => {
  if (typeof bc === 'function') bc = bc();
  if (!Array.isArray(bc)) bc = Object.keys(bc)
    .sort((a, b) => a === 'default' ? 1 : b === 'default' ? -1 : +a - +b)
    .map(k => [ k === 'default' ? k : +k, bc[k] ]);

  if (staticType != null) {
    const entry = bc.find(([ types ]) => types === staticType || (Array.isArray(types) && types.includes(staticType))) ?? bc.find(([ types ]) => types === 'default');
    if (!entry) return valUndefined();
    return typeof entry[1] === 'function' ? entry[1]() : entry[1];
  }

  const res = tmp(scope, T.jsval);
  const cases = [], pending = [];
  let def;
  for (const [ types, value ] of bc) {
    const typeIds = types === 'default' ? null : Array.isArray(types) ? types : [ types ];
    const body = [];
    if (typeIds) cases.push([ typeIds, body, fallthrough ]);
      else def = body;
    if (typeIds && !globalThis.precompile && usesAnyType(typeIds)) collectAssign(scope, res, body, value);
      else pending.push({ typeIds, body, value });
  }

  if (pending.length > 0) {
    // deferred case bodies reference temps live now, so branch scratch cannot reuse them
    const pinned = scope.tmpBusy.slice(scope.tmpPinnedFloor).filter(x => !x.deferred);
    if (!globalThis.precompile) {
      for (const slot of pinned) slot.deferred = true;
      scope.tmpPinnedFloor = scope.tmpBusy.length;
    }
    // A module's top level outside loops runs once and takes no caches (runsOnce): the branches made here, later,
    // are those of the loop this switch is in. They were made as if outside any, so a loop at a module's top level read
    // every property the uncached way (a test program's main loop, a module filling its tables)
    const rec = { scope, res, pending, pinned, chainLabel: scope.chainLabel, chainRes: scope.chainRes, loops: scope.topLevel ? scope.loops : null, types: -1 };
    if (globalThis.precompile) finalizeTypeSwitch(rec);
    else {
      scope._hasFinalizer = true;
      onFinalize(() => finalizeTypeSwitch(rec));
    }
  }

  stmt(scope, TypeSwitch(subject, cases, def));
  return res;
};

const typeIsOneOf = (type, types) =>
  types.map(t => Bin('==', T.i32, type, Const(T.i32, t))).reduce((a, b) => Bin('|', T.i32, a, b));

const allocVar = (scope, name, global = false, valType = T.jsval, redecl = false) => {
  const target = global ? globals : scope.locals;

  // already declared
  if (name in target) {
    if (redecl) {
      // a redeclaration shadows the old binding: move it aside under a unique name
      target['#redecl_' + name + uniqId(scope)] = target[name];
    } else {
      return name;
    }
  }

  target[name] = { type: valType };
  return name;
};

const getVarMetadata = (scope, name, global = false) => {
  const target = global ? globals : scope.locals;
  return target[name]?.metadata;
};

const setVarMetadata = (scope, name, global = false, metadata = {}) => {
  const target = global ? globals : scope.locals;
  target[name].metadata = metadata;
};

const addVarMetadata = (scope, name, global = false, metadata = {}) => {
  const target = global ? globals : scope.locals;

  target[name].metadata ??= {};
  for (const x in metadata) {
    if (metadata[x] != null) target[name].metadata[x] = metadata[x];
  }
};

const HOIST_DECL = 1;
// module let/const: seen by inner functions only, the module body keeps its tdz
const HOIST_LEXICAL = 2;
const markVarHoists = (scope, body, moduleTop = false) => {
  scope.hoists ??= new Map();

  const mark = (pattern, kind = HOIST_DECL) => {
    if (!pattern) return;
    const add = name => {
      if (scope.topLevel && name in builtinVars) return;
      scope.hoists.set(name, kind);
    };
    if (typeof pattern === 'string') return void add(pattern);

    switch (pattern.type) {
      case 'Identifier': return void add(pattern.name);
      case 'AssignmentPattern': return mark(pattern.left, kind);
      case 'RestElement': return mark(pattern.argument, kind);
      case 'ArrayPattern':
        for (const x of pattern.elements) mark(x, kind);
        return;
      case 'ObjectPattern':
        for (const x of pattern.properties) mark(x.type === 'RestElement' ? x.argument : x.value, kind);
        return;
    }
  };

  const scan = node => {
    if (!node || typeof node !== 'object') return;

    switch (node.type) {
      case 'FunctionDeclaration':
        if (node._writes && node.id) mark(node.id);
        return;

      case 'FunctionExpression':
      case 'ArrowFunctionExpression':
      case 'ClassDeclaration':
      case 'ClassExpression':
        return;

      case 'VariableDeclaration':
        if (node.kind === 'var') for (const x of node.declarations) mark(x.id);
        return;
    }

    for (const k in node) {
      if (k[0] === '_') continue;
      const v = node[k];
      if (Array.isArray(v)) for (const x of v) scan(x);
      else scan(v);
    }
  };

  const stmts = body.type === 'Program' || body.type === 'BlockStatement' ? body.body : null;
  if (stmts) for (const x of stmts) {
    if (moduleTop && x.type === 'VariableDeclaration' && x.kind !== 'var') {
      for (const d of x.declarations) mark(d.id, HOIST_LEXICAL);
    }
    // a decorated class's binding holds what its decorators return
    if (moduleTop && x.type === 'ClassDeclaration' && x.decorators.length > 0) mark(x.id, HOIST_LEXICAL);
    scan(x);
  }
};

const materializeHoistedVar = (scope, name) => {
  const global = scope.topLevel;
  allocVar(scope, name, global);
  return global ? Global(name, globals[name]?.type ?? T.jsval) : Local(name, scope.locals[name]?.type ?? T.jsval);
};

const lookupHoistedVar = (scope, name) => {
  if (scope.hoists?.get(name) === HOIST_DECL) return materializeHoistedVar(scope, name);

  for (let cursor = scope.parentFunc; cursor; cursor = cursor.parentFunc) {
    if (cursor.topLevel && cursor.hoists?.has(name)) return materializeHoistedVar(cursor, name);
  }
};

const typeAnnoToPorfType = x => {
  if (!x) return null;
  if (TYPES[x.toLowerCase()] != null) return TYPES[x.toLowerCase()];

  switch (x) {
    case 'i32':
    case 'i64':
    case 'f64':
      return TYPES.number;
  }

  return null;
};
const typeAnnoToIrType = x => {
  switch (x) {
    case 'i32': return T.i32;
    case 'i64': return T.i64;
    case 'f64': return T.f64;
  }
  return null;
};

const extractTypeAnnotation = (decl, unwrapPromise = false) => {
  let a = decl;
  // a function type's annotation is its return type, a type predicate's the narrowed type
  while (a.typeAnnotation && a.type !== 'TSFunctionType' && a.type !== 'TSConstructorType' && a.type !== 'TSTypePredicate') a = a.typeAnnotation;
  if (unwrapPromise && a.type === 'TSTypeReference' && a.typeName?.name === 'Promise') a = a.typeParameters?.params?.[0];
  if (!a) return {};

  let types = null, type = null, irType = null;
  if (a.typeName) {
    type = a.typeName.name;
  }
  if (a.type === 'TSFunctionType' || a.type === 'TSConstructorType') type = 'function';
  if (a.type === 'TSTypePredicate') type = a.asserts ? 'undefined' : 'boolean';
  if (type == null && a.type.endsWith('Keyword')) {
    type = a.type.slice(2, -7).toLowerCase();
    if (type === 'void') type = 'undefined';
  } else if (a.type === 'TSArrayType') {
    type = 'array';
  } else if (a.type === 'TSUnionType') {
    types = [];
    for (const x of a.types) {
      const inner = extractTypeAnnotation(x);
      if (inner.types) for (const t of inner.types) {
        if (!types.includes(t)) types.push(t);
      }
    }
  }

  irType = typeAnnoToIrType(type);
  type = typeAnnoToPorfType(type);

  if (!types && type != null) types = [ type ];

  // outside precompile, string means string|bytestring and object any non-primitive (arrays, functions, proxies)
  if (!globalThis.precompile && type === TYPES.string) {
    type = null;
    types = [ TYPES.string, TYPES.bytestring ];
  }
  if (!globalThis.precompile && type === TYPES.object) type = types = null;

  return { type, types, irType };
};

const setLocalWithType = (scope, name, isGlobal, decl, tee = false, overrideType = undefined) => {
  const metadata = scope.locals[name]?.metadata;
  // assigning to an annotated local is `value as T`
  if (metadata?.typeAnnotation && !Array.isArray(decl) && decl.type !== 'TSAsExpression')
    decl = { type: 'TSAsExpression', expression: decl, typeAnnotation: metadata.typeAnnotation };
  const known = overrideType ?? metadata?.type ?? (Array.isArray(decl) ? null : getNodeType(scope, decl));
  if (!Array.isArray(decl) && known != null && known !== TYPES.undefined && known !== TYPES.number && known !== TYPES.boolean &&
      decl.type === 'CallExpression' && (decl.callee.name === '__Porffor_malloc' ||
        (decl.callee.type === 'MemberExpression' && decl.callee.object.name === 'Porffor' && decl.callee.property.name === 'malloc')))
    decl._porfMallocType = known;
  // promote to raw f64 only when semantic write analysis proved every visible write numeric
  if (!isGlobal && known === TYPES.number && scope.locals[name]?.type === T.jsval &&
      (metadata?.type === TYPES.number || metadata?.storageType === TYPES.number) &&
      !scope.closureOwnLocals?.[name] && !scope.closureCaptures?.[name] && !metadata?.read && !metadata?.param) {
    scope.locals[name].type = metadata.storageInt ? (metadata.storageWide ? T.i64 : T.i32) : T.f64;
  }
  // a jsval write fixes the representation, later writes must not promote it
  if (metadata && scope.locals[name]?.type === T.jsval) metadata.read = true;
  const ref = isGlobal ? Global(name, globals[name]?.type ?? T.jsval) : Local(name, scope.locals[name]?.type ?? T.jsval);
  const value = Array.isArray(decl) ? decl : generate(scope, decl, name);
  if (known != null && known !== TYPES.undefined && known !== TYPES.number && known !== TYPES.boolean) {
    const alloc = nKind(value) === K.Alloc ? value :
      (nKind(value) === K.Box && nKind(value[N_A]) === K.Alloc ? value[N_A] : null);
    if (alloc != null && alloc[N_B] === 0) alloc[N_B] = known;
  }
  setType(scope, name, known);
  assign(scope, ref, nType(ref) === T.jsval ? (nType(value) === T.jsval ? value : known != null && known !== TYPES.number ? valOf(value, known) : valNumber(value))
    : nType(ref) === nType(value) ? value
    : nType(ref) === T.f64 ? numValue(value)
    : nType(ref) === T.ptr ? JvPtr(value)
    : coerceValue(value, nType(ref)));
  return tee ? (nType(ref) === T.f64 || isWide(ref) ? valNumber(ref) : ref) : undefined;
};

const setDefaultFuncName = (decl, name) => {
  if (decl.id) return;

  if (decl.type === 'ClassExpression') {
    for (const x of decl.body.body) {
      if (x.static && x.key.name === 'name') return;
    }
  }

  name = name.split('#')[0];
  decl.id = { type: 'Identifier', name };
  decl._porfDefaultName = true;
};

const generatePatternDstr = (scope, tmpPrefix, pattern, init, defaultValue, emit) => {
  const tmpName = tmpPrefix + uniqId(scope);
  generateVarDstr(scope, 'const', tmpName, init, defaultValue, false);

  const tmpRef = Local(tmpName, scope.locals[tmpName]?.type ?? T.jsval);
  if (pattern.type === 'ArrayPattern') {
    const known = knownType(scope, getType(scope, tmpName));
    // (utf-16) strings iterate code points, so are not indexed directly
    const rec = iteratorRecord(scope, tmpRef, known, [ TYPES.array, TYPES.bytestring ]);
    const recNode = rec && identNode(rec[N_A]);
    const iterCall = name => ({ type: 'CallExpression', callee: identNode(name), arguments: [ recNode ] });
    const read = (indexed, iterated) => {
      if (!rec) return indexed;
      if (known != null && !(ownIteration() && [ TYPES.array, TYPES.bytestring ].includes(known))) return iterated;
      const test = { type: 'BinaryExpression', operator: '!==', left: recNode, right: identNode('undefined') };
      return { type: 'ConditionalExpression', test, consequent: iterated, alternate: indexed };
    };

    // defaults and non-name targets can grow the array, stay done once past its end
    const doneName = pattern.elements.some(e => e && e.type !== 'Identifier' && !(e.type === 'RestElement' && e.argument.type === 'Identifier')) ? '#dstr_done' + uniqId(scope) : null;
    if (doneName) generateVarDstr(scope, 'let', doneName, { type: 'Literal', value: false }, undefined, false);
    const indexedAt = i => {
      const element = memberNode(identNode(tmpName), { type: 'Literal', value: i }, true);
      if (!doneName) return element;
      return {
        type: 'ConditionalExpression',
        test: { type: 'LogicalExpression', operator: '||', left: identNode(doneName), right: { type: 'BinaryExpression', operator: '>=', left: { type: 'Literal', value: i }, right: memberNode(identNode(tmpName), identNode('length')) } },
        consequent: { type: 'SequenceExpression', expressions: [ { type: 'AssignmentExpression', operator: '=', left: identNode(doneName), right: { type: 'Literal', value: true } }, identNode('undefined') ] },
        alternate: element
      };
    };

    let i = 0;
    const elements = pattern.elements.slice();
    for (const e of elements) {
      if (!e) {
        if (rec) genStmt(scope, read(identNode('undefined'), iterCall('__Porffor_iterator_skip')));
        i++;
        continue;
      }

      if (e.type === 'RestElement') {
        if (e.argument.type === 'ArrayPattern' && !rec) {
          elements.push(...e.argument.elements);
        } else {
          const rest = { type: 'CallExpression', callee: identNode('__Porffor_array_rest'), arguments: [ identNode(tmpName), { type: 'Literal', value: i } ] };
          emit(e.argument, read(doneName ? { type: 'ConditionalExpression', test: identNode(doneName), consequent: { type: 'ArrayExpression', elements: [] }, alternate: rest } : rest,
            iterCall('__Porffor_iterator_rest')));
        }

        continue;
      }

      emit(e.type === 'AssignmentPattern' ? e.left : e,
        read(indexedAt(i), iterCall('__Porffor_iterator_step')),
        e.type === 'AssignmentPattern' ? e.right : undefined);

      i++;
    }

    if (rec) closeIterator(scope, rec);
  } else if (pattern.type === 'ObjectPattern') {
    emitIf(scope, nullish(scope, tmpRef, getType(scope, tmpName)),
      () => internalThrow(scope, 'TypeError', 'Cannot object destructure undefined or null'));

    const usedProps = [];
    const hasRest = pattern.properties.at(-1)?.type === 'RestElement';
    for (const prop of pattern.properties) {
      if (prop.type == 'Property') {
        let key = prop.key;
        // the rest excludes computed keys as property keys, evaluated once
        if (hasRest && prop.computed) {
          const keyName = '#dstr_key' + uniqId(scope);
          generateVarDstr(scope, 'const', keyName, { type: 'CallExpression', callee: identNode('__ecma262_ToPropertyKey'), arguments: [ key ] }, undefined, false);
          key = identNode(keyName);
        }
        usedProps.push(prop.computed ? key : getProperty(prop, true));

        const memberComputed = prop.computed || prop.key.type === 'Literal';
        emit(prop.value.type === 'AssignmentPattern' ? prop.value.left : prop.value,
          mayLack(memberNode(identNode(tmpName), key, memberComputed)),
          prop.value.type === 'AssignmentPattern' ? prop.value.right : undefined);
      } else if (prop.type === 'RestElement') {
        emit(prop.argument, {
          type: 'CallExpression',
          callee: { type: 'Identifier', name: '__Porffor_object_rest' },
          arguments: [
            { type: 'ObjectExpression', properties: [] },
            identNode(tmpName),
            ...usedProps
          ]
        });
      }
    }
  }
};

const generateVarDstr = (scope, kind, pattern, init, defaultValue, global) => {
  pattern = identNode(pattern);

  const topLevel = scope.topLevel;
  if (pattern.type === 'Identifier') {
    const name = pattern.name;
    if (pattern._boxed) {
      // the box exists before the initializer runs, closures in it snapshot the box too
      generateVarDstr(scope, kind, { ...pattern, _boxed: false }, { type: 'ObjectExpression', properties: [] }, undefined, global);
      const value = memberNode(pattern, identNode('v'));
      const write = x => {
        if (isFuncType(x.type)) setDefaultFuncName(x, name);
        genStmt(scope, { type: 'AssignmentExpression', operator: '=', left: value, right: x });
      };
      if (init) write(init);
      if (defaultValue) emitIf(scope, Bin('==', T.jsval, generate(scope, value), valUndefined()), () => write(defaultValue));
      return valUndefined();
    }

    // const p = list[i] in the loop counting i up: the elements ahead are asked for
    if (init?.type === 'MemberExpression' && init.computed && init.property.type === 'Identifier' && scope.inductions?.length > 0 &&
      scope.inductions[scope.inductions.length - 1] === init.property.name && prefetches()) init._prefetch = true;
    // redeclarations share the last one's writes
    const binding = pattern._variable?.node ?? pattern;

    if (init?.type === 'ClassExpression' && (init.decorators.length > 0 || init._inLoop)) setDefaultFuncName(init, name);
    else if (init && isFuncType(init.type)) {
      // opt: declare directly from the function expression
      setDefaultFuncName(init, name);
      init._varInit = true;
      // static elements may use the var before it is assigned
      if (kind === 'var' && init.type === 'ClassExpression') allocVar(scope, name, global);
      const [ func ] = generateFunc(scope, init, true);
      pattern._func = func;
      if (pattern._tdzCheck) tdzInit(scope, name);
      // direct calls resolve the binding through its scope, not a program-wide name another function may share
      bindNamedFunction(scope, name, func);

      const funcName = init.id?.name;
      if (name !== funcName && funcName in funcIndex) {
        setFuncIndex(name, funcIndex[funcName]);
        delete funcIndex[funcName];
      }

      // an earlier-generated function already read the hoisted global
      const hoistRead = global && name in globals;
      // globalThis gets a var's function as is when it has no global, let/const never
      if (!hoistRead && directCallOnlyFunctionBinding(scope, kind, name, pattern, func)) {
        func.varBound = kind !== 'var';
        return valUndefined();
      }
      func.varBound = true;

      // var/let function exprs need their binding value immediately (e.g. constructor .prototype reads), const stays lazy
      if (kind !== 'const' || hoistRead || hasClosureCaptures(func) || scope.closureOwnLocals?.[name]) {
        allocVar(scope, name, global);
        setVarMetadata(scope, name, global, { kind, writes: binding._writes, foreignWrite: binding._foreignWrite });
        setLocalWithType(scope, name, global, materializeFunctionValue(scope, func), false, TYPES.function);
      }

      // mirror the binding into the closure env when an inner closure captures it
      if (scope.closureOwnLocals?.[name]) mirrorToClosureEnv(scope, name);

      return valUndefined();
    }

    if (defaultValue && isFuncType(defaultValue.type)) {
      setDefaultFuncName(defaultValue, name);
    }

    if (topLevel && name in builtinVars) {
      if (kind !== 'var') return internalThrow(scope, 'SyntaxError', `Identifier '${unhackName(name)}' has already been declared`);
      if (!init) return valUndefined();

      allocVar(scope, name, global);
      setVarMetadata(scope, name, global, { kind });
      setLocalWithType(scope, name, global, init);
      return valUndefined();
    }

    const typed = typedInput && pattern.typeAnnotation && extractTypeAnnotation(pattern);
    const redecl = name in (global ? globals : scope.locals);
    allocVar(scope, name, global, typed?.irType ?? T.jsval);

    const metadata = { kind, writes: binding._writes, foreignWrite: binding._foreignWrite };
    if (pattern._appended) metadata.appended = true;
    // read before any write it can observe undefined, so no raw slot
    if (pattern._storageType != null && !((pattern._uninitialized || kind === 'var') && pattern._storageHazardRef)) {
      metadata.storageType = pattern._storageType;
      if (storageInt(pattern)) {
        metadata.storageInt = true;
        if (storageWide(pattern)) { metadata.storageWide = true; metadata.storageBits = storageBits(pattern); }
      }
    }
    if (redecl) {
      // a redeclaration is a new binding sharing the slot: drop stale type info, but pin
      // the value type (read) as earlier IR may already reference the local
      const oldMd = (global ? globals : scope.locals)[name].metadata;
      if (oldMd) {
        delete oldMd.type;
        delete oldMd.types;
        delete oldMd.typeAnnotation;
        delete oldMd.storageType;
      }
      addVarMetadata(scope, name, global, { ...metadata, read: true });
    } else {
      setVarMetadata(scope, name, global, metadata);
    }
    if (typed) addVarMetadata(scope, name, global, { ...typed, typeAnnotation: pattern.typeAnnotation });

    if (init) {
      setLocalWithType(scope, name, global, init, false, typed?.type);

      if (defaultValue) {
        const ref = global ? Global(name, globals[name]?.type ?? T.jsval) : Local(name, scope.locals[name]?.type ?? T.jsval);
        const doDefault = () => {
          assign(scope, ref, coerceValue(generate(scope, defaultValue, name), nType(ref)));
          setType(scope, name, getNodeType(scope, defaultValue), true);
        };
        const st = getType(scope, name);
        if (st === TYPES.undefined) doDefault();
        else if (st == null) emitIf(scope, Bin('==', T.jsval, ref, valUndefined()), doDefault);
      }
    } else {
      // a let is undefined at its declaration, again on every loop iteration
      const ref = global ? Global(name, globals[name]?.type ?? T.jsval) : Local(name, scope.locals[name]?.type ?? T.jsval);
      if (kind === 'let' && !typed && nType(ref) === T.jsval) assign(scope, ref, valUndefined());
      setInferred(scope, name, null, global);
    }

    if (scope.closureOwnLocals?.[name] && (init || (!redecl && kind !== 'var'))) {
      mirrorToClosureEnv(scope, name, init ? closureLocalReadNode(name) : DEFAULT_VALUE);
    }
    if (pattern._tdzCheck) tdzInit(scope, name);

    return valUndefined();
  }

  if (pattern.type === 'ArrayPattern') {
    generatePatternDstr(scope, '#destructure', pattern, init, defaultValue,
      (target, value, def) => generateVarDstr(scope, kind, target, value, def, global));
    return valUndefined();
  }

  if (pattern.type === 'ObjectPattern') {
    generatePatternDstr(scope, '#destructure', pattern, init, defaultValue,
      (target, value, def) => generateVarDstr(scope, kind, target, value, def, global));
    return valUndefined();
  }
};

const generatePatternAssign = (scope, pattern, init, defaultValue) => {
  pattern = identNode(pattern);

  if (pattern.type === 'Identifier' && defaultValue && isFuncType(defaultValue.type)) {
    setDefaultFuncName(defaultValue, pattern.name);
  }

  if (pattern.type === 'MemberExpression' && init?.type === 'MemberExpression' &&
      pattern.object.type !== 'Super' && pattern.property.type !== 'PrivateIdentifier') {
    // a.b = c.d: bind source key, target object and property up-front for evaluation order
    const id = uniqId(scope);
    const sourceKeyName = '#assign_source_key' + id;
    const targetObjectName = '#assign_target_obj' + id;
    const targetPropertyName = '#assign_target_prop' + id;
    const rhsName = '#assign_value' + id;

    generateVarDstr(scope, 'const', sourceKeyName, {
      type: 'CallExpression',
      callee: { type: 'Identifier', name: '__ecma262_ToPropertyKey' },
      arguments: [ getProperty(init) ]
    }, undefined, false);
    generateVarDstr(scope, 'const', targetObjectName, pattern.object, undefined, false);
    generateVarDstr(scope, 'const', targetPropertyName, getProperty(pattern), undefined, false);
    generateVarDstr(scope, 'const', rhsName,
      memberNode(init.object, identNode(sourceKeyName), true), defaultValue, false);
    genStmt(scope, {
      type: 'AssignmentExpression',
      operator: '=',
      left: memberNode(identNode(targetObjectName), identNode(targetPropertyName), true),
      right: identNode(rhsName)
    });
    return valUndefined();
  }

  if (pattern.type === 'Identifier' || pattern.type === 'MemberExpression') {
    let right = init;

    if (defaultValue) {
      const tmpName = '#assign' + uniqId(scope);
      generateVarDstr(scope, 'const', tmpName, init, undefined, false);
      right = {
        type: 'ConditionalExpression',
        test: {
          type: 'BinaryExpression',
          operator: '===',
          left: identNode(tmpName),
          right: identNode('undefined')
        },
        consequent: defaultValue,
        alternate: identNode(tmpName)
      };
    }

    genStmt(scope, {
      type: 'AssignmentExpression',
      operator: '=',
      left: pattern,
      right
    });
    return valUndefined();
  }

  if (pattern.type === 'ArrayPattern') {
    generatePatternDstr(scope, '#assign_dstr', pattern, init, defaultValue,
      (target, value, def) => generatePatternAssign(scope, target, value, def));
    return valUndefined();
  }

  if (pattern.type === 'ObjectPattern') {
    generatePatternDstr(scope, '#assign_dstr', pattern, init, defaultValue,
      (target, value, def) => generatePatternAssign(scope, target, value, def));
    return valUndefined();
  }
};

const generateVar = (scope, decl) => {
  if (!globalThis.precompile) for (const d of decl.declarations) {
    const c = d.id.type === 'Identifier' ? classOf(d.init) : null;
    if (c) classThisSlots.set(d.id.name, getKnownThisSlots(c));
  }
  const global = scope.topLevel;

  for (const x of decl.declarations) {
    const m = mark(scope);
    // var initializers inside with statements assign through them
    generateVarDstr(scope, decl.kind, x.id, x.id._withs ? undefined : x.init, undefined, global);
    if (x.id._withs && x.init) genStmt(scope, { type: 'AssignmentExpression', operator: '=', left: x.id, right: x.init });
    // type feedback (feedbackPlan): the fast copy checks the value is a number, holds it as a double and reads that,
    // else goes on in the generic copy from the same place, whose locals hold what the fast copy's do
    const planned = scope._feedbackPlan?.get(x.id);
    if (planned) {
      if (scope._feedbackFast) {
        const ref = Local(x.id.name, scope.locals[x.id.name]?.type ?? T.jsval);
        if (nType(ref) === T.jsval) emitIf(scope, Bin('!=', T.i32, JvType(ref), Const(T.i32, TYPES.number)), () => {
          stmt(scope, RawC([ 'porf_tf_fallback(' + planned.label.slice(3) + ')' ]));
          stmt(scope, RawC([ 'goto ' + planned.label ]));
        });
        assign(scope, local(scope, planned.shadow, T.f64), nType(ref) === T.jsval ? JvNum(ref) : coerceValue(ref, T.f64));
      } else stmt(scope, RawC(planned.label + ':;', false));
    }
    release(scope, m);
  }

  return valUndefined();
};

const getProperty = (decl, forceValueStr = false) => {
  const prop = decl.property ?? decl.key;
  if (decl.computed) return prop;

  if (prop.name != null) return {
    type: 'Literal',
    value: prop.name,
  };

  if (forceValueStr && prop.value != null) return {
    ...prop,
    value: prop.value.toString()
  };

  return prop;
};

const propertyNameForError = decl => {
  const prop = getProperty(decl, true);
  if (prop.type === 'Literal' && prop.value !== undefined) return String(prop.value);

  const value = knownValue(prop);
  if (value !== unknownValue && value !== undefined) return String(value);
};

const exprText = node => {
  if (node.type === 'Identifier') return unhackName(node.name);
  if (node.type === 'ThisExpression') return 'this';
  if (node.type === 'MemberExpression' && !node.computed) return `${exprText(node.object)}.${node.property.name}`;
  if (node.type === 'MemberExpression' && node.property.type === 'Literal') return `${exprText(node.object)}[${JSON.stringify(node.property.value)}]`;
  return '(intermediate value)';
};

const propertyErrorMessage = (action, target, decl) => {
  if (Prefs.d && decl) {
    const name = propertyNameForError(decl);
    const object = exprText(decl.object);
    return `Cannot ${action} property ${name != null ? `'${name}' ` : ''}of ${target}` + (object !== '(intermediate value)' ? ` (${object})` : '');
  }
  return `Cannot ${action} property of ${target}`;
};

const globalThisBindingName = (scope, decl) => {
  if (decl.type !== 'MemberExpression') return;
  const viaThis = decl.object.type === 'ThisExpression' && scope.topLevel && !Prefs.module;
  if (!viaThis && (decl.object.type !== 'Identifier' || decl.object.name !== 'globalThis' || decl.object._resolvedBinding)) return;

  const name = propertyNameForError(decl);
  // top-level this only reaches declared globals, the rest stay plain properties
  if (viaThis && name != null && lookupName(scope, name)[0] == null && lookupHoistedVar(scope, name) == null) return;
  // only script vars and functions are global object properties
  if (name == null || moduleVars.has(name)) return;
  const kind = scriptVariables?.[name]?.kind ?? lookupName(scope, name)[0]?.metadata?.kind;
  if (kind != null && kind !== 'var') return;
  if (/^[A-Za-z_$][0-9A-Za-z_$]*$/.test(name) && !(name in builtinVars)) return name;
};

const bindMemberTarget = (scope, member, prefix, coerceKey = false) => {
  const id = uniqId(scope);
  const objName = prefix + 'obj' + id;
  if (member.object.type !== 'Super') generateVarDstr(scope, 'const', objName, member.object, undefined, false);

  let property = member.property;
  if (member.computed && member._closureSlot == null) {
    const keyName = prefix + 'key' + id;
    generateVarDstr(scope, 'const', keyName, member.property, undefined, false);
    property = identNode(keyName);
    if (coerceKey && knownType(scope, getType(scope, keyName)) !== TYPES.number) {
      // a nullish base throws before its key is converted
      if (member.object.type !== 'Super') emitIf(scope, nullish(scope, generate(scope, identNode(objName)), knownType(scope, getType(scope, objName))), () => internalThrow(scope, 'TypeError', 'Cannot read properties of null or undefined'));
      generateVarDstr(scope, 'const', keyName + 'p', {
        type: 'ConditionalExpression',
        test: { type: 'BinaryExpression', operator: '===', left: { type: 'UnaryExpression', operator: 'typeof', prefix: true, argument: property }, right: { type: 'Literal', value: 'number' } },
        consequent: property,
        alternate: { type: 'CallExpression', callee: identNode('__ecma262_ToPropertyKey'), arguments: [ property ] }
      }, undefined, false);
      property = identNode(keyName + 'p');
    }
  }

  return memberNode(member.object.type === 'Super' ? member.object : identNode(objName), property, member.computed, {
    _closureSlot: member._closureSlot,
    _skipChainDepth: member._skipChainDepth
  });
};

const isIdentAssignable = (scope, name, op = '=') => {
  if (!scope.strict && op === '=') return true;

  if (lookupName(scope, name)[0] != null || scope.closureCaptures?.[name] || scope.closureOwnLocals?.[name]) return true;

  if (lookupHoistedVar(scope, name) != null) return true;

  if (hasFuncWithName(name) && scope.name !== name) return true;

  return false;
};

// todo: generate this array procedurally
const builtinPrototypeGets = ['size', 'description', 'byteLength', 'byteOffset', 'buffer', 'detached', 'resizable', 'growable', 'maxByteLength', 'name', 'message', 'constructor', 'source', 'flags', 'global', 'ignoreCase', 'multiline', 'dotAll', 'unicode', 'sticky', 'hasIndices', 'unicodeSets', 'lastIndex', 'disposed'];

const ctHash = prop => {
  if (!Prefs.ctHash || !prop || prop.computed || prop.optional) return null;

  prop = prop.property.name;
  // typed arrays treat Infinity and NaN as numeric keys
  if (!prop || prop === '__proto__' || prop === 'Infinity' || prop === 'NaN' || !byteStringable(prop)) return null;

  let i = 0;
  const len = prop.length;
  let hash = 374761393;

  const rotl = (n, k) => (n << k) | (n >>> (32 - k));
  const read = () => (prop.charCodeAt(i + 3) << 24 | prop.charCodeAt(i + 2) << 16 | prop.charCodeAt(i + 1) << 8 | prop.charCodeAt(i));

  for (; i + 4 <= len; i += 4) {
    hash = Math.imul(rotl(hash + Math.imul(read(), 3266489917), 17), 668265263);
  }

  let tail = 0;
  if (i < len) tail |= prop.charCodeAt(i);
  if (i + 1 < len) tail |= prop.charCodeAt(i + 1) << 8;
  if (i + 2 < len) tail |= prop.charCodeAt(i + 2) << 16;
  if (i < len) hash = Math.imul(rotl(hash + Math.imul(tail, 3266489917), 17), 668265263);

  hash = Math.imul(hash ^ (hash >>> 15), 2246822519);
  hash = Math.imul(hash ^ (hash >>> 13), 3266489917);
  return (hash ^ (hash >>> 16));
};


// node can't change a variable
const runsNoCode = (scope, node) => {
  const t = node.type;
  return t === 'Literal' || (t === 'Identifier' && !ifIdentifierErrors(scope, node)) || t === 'ThisExpression';
};

// a binding only its own function writes is unchanged by from..to unless it writes it or suspends
let dynamicScope, suspendAt;
const unwrittenIn = (ident, from, to) => {
  const v = !dynamicScope && ident?.type === 'Identifier' && ident._resolvedVariable;
  if (!v || v.node._foreignWrite || v.inParams || typeof from !== 'number' || typeof to !== 'number') return false;
  if (v.kind !== 'let' && (v.kind !== 'var' || v.scope?.type === 'Program')) return false;
  return !v.node._writeAt?.some(x => x >= from && x < to) && !suspendAt.some(x => x >= from && x < to);
};

// x @= y reads x before y, which may reassign it (x += (x = 1))
const readBeforeRight = (scope, cur, right, target = null) => runsNoCode(scope, right) || unwrittenIn(target, right.start, right.end) ? cur : snapshot(scope, cur);

// x += y extends x's string in place: code that y runs may have done so to the one read before it
const heldBefore = (scope, cur, right) => {
  const length = tmp(scope, T.u32, Call('porf_str_length', [ cur ], T.u32)), value = reuse(scope, right());
  return [ Call('porf_str_was', [ cur, length ], T.jsval), value ];
};

// copy reads a later argument may change (f(x, x++))
const generateArgs = (scope, args) => {
  let last = args.length - 1;
  while (last >= 0 && runsNoCode(scope, args[last])) last--;
  return args.map((a, i) => i < last && !unwrittenIn(a, args[i + 1].start, args[last].end) ? snapshot(scope, generate(scope, a)) : reuse(scope, generate(scope, a)));
};

// too big or stateful to repeat per type
const CODE_NODES = new Set([ 'CallExpression', 'NewExpression', 'ImportExpression', 'TaggedTemplateExpression', 'AssignmentExpression', 'UpdateExpression', 'AwaitExpression', 'YieldExpression',
  'FunctionExpression', 'ArrowFunctionExpression', 'ClassExpression' ]);
const runsCode = node => findAny(node, n => CODE_NODES.has(n.type));

// obj[key] op= right, with right generated once
const generateSplitAssign = (scope, decl, op, object, property, objectKnown, propertyKnown) => {
  const obj = tmp(scope, T.jsval, coerceValue(object, T.jsval)), key = tmp(scope, T.jsval, coerceValue(property, T.jsval));
  if (propertyKnown !== TYPES.number) {
    // a nullish base throws before its key is converted
    emitIf(scope, nullish(scope, obj, objectKnown), () => internalThrow(scope, 'TypeError', 'Cannot read properties of null or undefined'));
    emitIf(scope, Un('!', T.i32, JvIsNum(key)), () => assign(scope, key, builtinCall(scope, '__ecma262_ToPropertyKey', [ key ])));
  }
  const name = (value, type) => ({ type: 'Identifier', name: reuseNamed(scope, value)[N_A], _type: type });
  const target = memberNode(name(obj, objectKnown), name(key, propertyKnown), true);

  const cur = tmp(scope, T.jsval), res = tmp(scope, T.jsval);
  const read = () => assign(scope, cur, coerceValue(generate(scope, target), T.jsval));
  const write = value => generate(scope, { type: 'AssignmentExpression', operator: '=', left: target, right: name(value) });
  const rightType = knownType(scope, getNodeType(scope, decl.right));
  const right = () => reuse(scope, coerceValue(generate(scope, decl.right), T.jsval));

  // only plain objects hold ropes
  if (op === '+' && objectKnown == null && rightType !== TYPES.number) {
    const isObject = Bin('==', T.i32, JvType(obj), Const(T.i32, TYPES.object));
    const hash = tmp(scope, T.i32);
    emitIf(scope, isObject, () => {
      assign(scope, key, builtinCall(scope, '__ecma262_ToPropertyKey', [ key ]));
      assign(scope, hash, builtinCall(scope, '__Porffor_object_hash', [ key ], T.i32));
      assign(scope, cur, builtinCall(scope, '__Porffor_object_getAppend', [ obj, key, hash, Const(T.i32, 0) ]));
    }, read);
    const r = right();
    emitIf(scope, isObject,
      () => assign(scope, res, ropeMemberStore(scope, obj, key, hash, cur, r, rightType, scope.strict, value => builtinCall(scope, scope.strict ? '__Porffor_object_setStrict' : '__Porffor_object_set', [ obj, key, value ]))),
      () => assign(scope, res, coerceValue(write(performOp(scope, op, cur, r, null, rightType)), T.jsval)));
    return builtinCall(scope, '__Porffor_rope_flat', [ res ]);
  }

  read();
  return write(performOp(scope, op, cur, right(), null, rightType));
};

const generateAssign = (scope, decl, valueUnused = false) => {
  // NamedEvaluation, not for parenthesized targets
  if (decl.left.type === 'Identifier' && decl.left._resolvedVariable && decl.left.start === decl.start && isFuncType(decl.right.type) && [ '=', '||=', '&&=', '??=' ].includes(decl.operator)) setDefaultFuncName(decl.right, decl.left.name);

  if (decl.left._tdz) {
    if (decl.operator === '=') exprStmt(scope, generate(scope, decl.right));
    return internalThrow(scope, 'ReferenceError', `Cannot access '${unhackName(decl.left.name)}' before initialization`);
  }
  if (decl.left._tdzCheck) tdzCheck(scope, decl.left.name);

  // const assignment throws after the right side runs
  if (decl.left.type === 'Identifier' && decl.left._resolvedVariable?.kind === 'const') {
    const op = assignmentOp(decl.operator), check = logicalChecks[op];
    const fail = () => internalThrow(scope, 'TypeError', `Cannot assign to constant variable ${unhackName(decl.left.name)}`);
    if (check) {
      const cur = reuse(scope, coerceValue(generate(scope, decl.left), T.jsval));
      emitIf(scope, check(scope, cur, getNodeType(scope, decl.left)), () => {
        exprStmt(scope, generate(scope, decl.right));
        fail();
      });
      return cur;
    }
    exprStmt(scope, op === '=' ? generate(scope, decl.right)
      : performOp(scope, op, readBeforeRight(scope, generate(scope, decl.left), decl.right), generate(scope, decl.right), getNodeType(scope, decl.left), getNodeType(scope, decl.right)));
    return fail();
  }

  if (decl.left.type === 'Identifier' && decl.left._selfBinding) {
    if (scope.strict || decl.left._classBinding) return internalThrow(scope, 'TypeError', `Cannot assign to constant variable ${decl.left.name}`);

    const v = generate(scope, decl.right);
    if (valueUnused) { exprStmt(scope, v); return valUndefined(); }
    return v;
  }

  if (decl.left.type === 'Identifier' && ((decl.left._closureFunc && !(decl.left.name in scope.locals)) || scope.closureOwnLocals?.[decl.left.name])) {
    return generateAssign(scope, {
      ...decl,
      left: closureEnvNode(scope, decl.left.name, decl.left._closureFunc ?? scope.ast),
      _appended: decl.left._resolvedVariable?.node._appended
    }, valueUnused);
  }

  const { type, name } = decl.left;
  let [ local, isGlobal ] = lookupName(scope, name);
  if (local === undefined && type === 'Identifier' && lookupHoistedVar(scope, name)) {
    [ local, isGlobal ] = lookupName(scope, name);
  }
  // a variable of a module whose unit comes later
  if (local === undefined && type === 'Identifier' && moduleVars.has(name)) {
    allocVar(scope, name, true);
    [ local, isGlobal ] = lookupName(scope, name);
  }

  const op = assignmentOp(decl.operator);
  const as = op === '=' || logicalChecks[op] ? null : elementAs(scope, op, decl.left, decl.right);
  const compound = (cur, curType = null) => performOp(scope, op, readBeforeRight(scope, cur, decl.right), generateOperand(scope, decl.right, as), curType, getNodeType(scope, decl.right));

  // logical assignment ops short-circuit: x @= y is x @ (x = y), NOT x = x @ y
  // (the store only happens on the branch that evaluates the right)
  const check = logicalChecks[op];
  if (check) {
    if (local !== undefined) {
      // fast path: conditional in-place store, the var itself is the result: if (check(x)) x = y
      const ref = isGlobal ? Global(name, globals[name]?.type ?? T.jsval) : Local(name, scope.locals[name]?.type ?? T.jsval);
      const cond = check(scope, ref, getType(scope, name));
      const type = knownType(scope, getNodeType(scope, decl));
      emitIf(scope, cond, () => setLocalWithType(scope, name, isGlobal, decl.right));
      // the store is conditional, so the right's type isn't the variable's
      setInferred(scope, name, type, isGlobal);
      return valueUnused ? valUndefined() : (isGlobal ? Global(name, globals[name]?.type ?? T.jsval) : Local(name, scope.locals[name]?.type ?? T.jsval));
    }

    // member/other: x @= y -> x @ (x = y), bases/keys evaluated once before the RHS via temp-backed member nodes
    let left = decl.left;
    let rightLeft = left;
    if (type === 'MemberExpression') {
      left = bindMemberTarget(scope, decl.left, '#logical_');
      rightLeft = { ...left };
    }

    return generate(scope, {
      type: 'LogicalExpression',
      operator: op,
      left,
      right: { type: 'AssignmentExpression', operator: '=', left: rightLeft, right: decl.right }
    }, undefined, valueUnused);
  }

  // each receiver type's branch makes its own copy of the right, which would see the types the copy before it assigned
  if (op !== '=' && type === 'MemberExpression' && !globalThis.precompile && decl.left.object.type !== 'Super' &&
    decl.left.property.type !== 'PrivateIdentifier' && decl.left._closureSlot == null && writtenVars(decl.right)) {
    const left = bindMemberTarget(scope, decl.left, '#compound_', knownType(scope, getNodeType(scope, getProperty(decl.left))) !== TYPES.number);
    return generate(scope, {
      type: 'AssignmentExpression',
      operator: '=',
      left: { ...left },
      right: { type: 'BinaryExpression', operator: op, left, right: decl.right }
    }, undefined, valueUnused);
  }

  if (type === 'MemberExpression' && decl.left.object.type === 'Super') {
    const thisVal = reuse(scope, generate(scope, decl.left.object._this));
    let key = reuse(scope, generate(scope, getProperty(decl.left)));
    const base = reuse(scope, generate(scope, decl.left.object));
    if (op !== '=') key = reuse(scope, toPropertyKey(scope, key, decl.left.computed));

    const value = reuse(scope, coerceValue(op === '=' ? generate(scope, decl.right) : compound(builtinCall(scope, '__Porffor_object_getWithReceiver', [ base, key, thisVal ])), T.jsval));
    const ok = builtinCall(scope, '__Porffor_object_setWithReceiver', [ base, key, value, thisVal ]);
    if (scope.strict) emitIf(scope, JvFalsy(ok), () => internalThrow(scope, 'TypeError', 'Cannot assign to super property'));
      else exprStmt(scope, ok);
    return valueUnused ? valUndefined() : value;
  }

  if (type === 'MemberExpression' && decl.left.property.type === 'PrivateIdentifier') {
    const obj = reuse(scope, generate(scope, decl.left.object));
    const value = reuse(scope, coerceValue(op === '=' ? generate(scope, decl.right) : compound(privateGet(scope, decl.left.property, obj)), T.jsval));
    exprStmt(scope, privateSet(scope, decl.left.property, obj, value));
    return valueUnused ? valUndefined() : value;
  }

  if (type === 'MemberExpression' && decl.left._closureSlot != null) {
    const slot = decl.left._closureSlot - 1;
    const env = reuse(scope, generate(scope, decl.left.object));
    const previous = op === '=' ? null : reuse(scope, generateMember(scope, decl.left, env));
    const appended = op === '+' && decl._appended, held = appended && !runsNoCode(scope, decl.right) ? heldBefore(scope, previous, () => generate(scope, decl.right)) : null;
    const right = held?.[1] ?? generate(scope, decl.right);
    const value = reuse(scope, coerceValue(op === '=' ? right
      : appended ? appendOp(scope, held?.[0] ?? previous, right, null, getNodeType(scope, decl.right))
      : performOp(scope, op, previous, right, null, getNodeType(scope, decl.right)), T.jsval));
    stmt(scope, Store('f64', JvPtr(env), 8 + slot * 16, JvNum(value)));
    stmt(scope, Store('u8', JvPtr(env), 16 + slot * 16, JvType(value)));
    stmt(scope, If(canReferenceCheck(scope, value), [
      GcBarrier(JvPtr(env), Const(T.i32, TYPES.__porffor_closureenv), 1)
    ]));
    return valueUnused ? valUndefined() : decl._appended ? Call('porf_str_seal', [ value ]) : value;
  }

  if (type === 'MemberExpression' && !decl.left.computed && decl.left.property.name === 'length' && !decl._internalAssign) {
    const known = knownType(scope, getNodeType(scope, decl.left.object));

    const storeLength = (p, ensureArray = null) => {
      const ptr = reuse(scope, p);
      const newVal = reuse(scope, op === '=' ? generate(scope, decl.right) : compound(Box(Convert(T.f64, LenGet(ptr)), Const(T.i32, TYPES.number)), TYPES.number));
      const lenValue = Convert(T.u32, numValue(newVal));
      // user arrays go through ArraySetLength (RangeError, non-writable length, non-configurable elements)
      const arrLenSet = () => globalThis.precompile ? stmt(scope, ArrLenSet(ptr, lenValue))
        : exprStmt(scope, builtinCall(scope, '__Porffor_array_setLengthValue', [ Box(ptr, Const(T.i32, TYPES.array)), newVal, Box(Const(T.i32, scope.strict ? 1 : 0), Const(T.i32, TYPES.boolean)) ]));
      if (ensureArray === true) {
        arrLenSet();
      } else if (ensureArray) {
        emitIf(scope, ensureArray,
          arrLenSet,
          () => stmt(scope, LenSet(ptr, lenValue)));
      } else {
        stmt(scope, LenSet(ptr, lenValue));
      }
      return newVal;
    };

    // only array lengths are writable, builtins write others directly
    if (globalThis.precompile ? known != null && (known & TYPE_FLAGS.length) !== 0 : known === TYPES.array) {
      const v = storeLength(JvPtr(generate(scope, decl.left.object)), known === TYPES.array);
      return valueUnused ? valUndefined() : v;
    }
    if (known != null) return generate(scope, { ...decl, _internalAssign: true }, undefined, valueUnused);

    const obj = tmp(scope, T.jsval, coerceValue(generate(scope, decl.left.object), T.jsval));
    decl = { ...decl, left: { ...decl.left, object: identNode(obj[N_A]) } };
    if (runsCode(decl.right)) {
      const value = op === '=' ? decl.right : { type: 'BinaryExpression', operator: op, left: decl.left, right: decl.right };
      return generateAssign(scope, { ...decl, operator: '=', right: identNode(tmp(scope, T.jsval, coerceValue(generate(scope, value), T.jsval))[N_A]) }, valueUnused);
    }
    const res = tmp(scope, T.jsval);
    const isArray = Bin('==', T.i32, JvType(obj), Const(T.i32, TYPES.array));
    emitIf(scope, globalThis.precompile ? Bin('!=', T.i32, Bin('&', T.i32, JvType(obj), Const(T.i32, TYPE_FLAGS.length)), Const(T.i32, 0)) : isArray,
      () => assign(scope, res, coerceValue(storeLength(JvPtr(obj), globalThis.precompile ? isArray : true), T.jsval)),
      () => assign(scope, res, generate(scope, { ...decl, _internalAssign: true })));
    return valueUnused ? valUndefined() : res;
  }

  if (type === 'MemberExpression') {
    const object = decl.left.object;
    const property = getProperty(decl.left);
    const propertyType = getNodeType(scope, property);
    const propertyKnown = knownType(scope, propertyType);
    const canFastComputedIndex = decl.left.computed && propertyKnown === TYPES.number;
    const globalThisName = op === '=' && globalThisBindingName(scope, decl.left);
    const objectType = getNodeType(scope, object);
    const objectKnown = knownType(scope, objectType);
    const objectKnownValue = knownValue(object);

    // opt: do not mark prototype funcs as referenced to optimize this in them
    if (object?.property?.name === 'prototype' && isFuncType(decl.right.type)) decl.right._doNotMarkFuncRef = true;

    const snapshotRef = v => nKind(v) === K.Local || nKind(v) === K.Global ? tmp(scope, nType(v), v) : reuse(scope, v);
    const needSnapshot = op === '=' ? decl.right.type !== 'Literal' && decl.right.type !== 'Identifier' : runsCode(decl.right);
    const obj = needSnapshot ? snapshotRef(generate(scope, object)) : reuse(scope, generate(scope, object));
    const key = generate(scope, property);
    const prop = reuseKey(scope, key) ?? (needSnapshot ? snapshotRef(key) : reuse(scope, key));
    if (op !== '=' && decl.left.computed && (objectKnown == null || objectKnown === TYPES.array) && (propertyKnown == null || canFastComputedIndex) && runsCode(decl.right))
      return generateSplitAssign(scope, decl, op, obj, prop, objectKnown, propertyKnown);
    const simpleValue = op === '=' ? reuse(scope, generate(scope, decl.right)) : null;

    const hash = ctHash(decl.left);
    // writes can reach inherited setters
    if (!globalThis.precompile) demandMemberRead(scope, decl.left);

    // compound ops reuse one converted key for their get + set
    const keyOf = () => {
      if (!decl.left.computed || op === '=') return prop;
      // a nullish base throws before its key is converted
      emitIf(scope, nullish(scope, obj, knownType(scope, getNodeType(scope, object))), () => internalThrow(scope, 'TypeError', 'Cannot read properties of null or undefined'));
      return builtinCall(scope, '__ecma262_ToPropertyKey', [ prop ]);
    };
    const setBuiltin = scope.strict ? '__Porffor_object_setStrict' : '__Porffor_object_set';

    if (globalThisName) {
      // globalThis.x writes both the global binding and the object property
      const declared = globals[globalThisName]?.metadata?.kind === 'var';
      allocVar(scope, globalThisName, true);
      if (!declared) setVarMetadata(scope, globalThisName, true, { kind: 'var', globalThisWrite: true });

      const v = simpleValue;
      assign(scope, Global(globalThisName, T.jsval), v);
      exprStmt(scope, builtinCall(scope, setBuiltin, [ obj, keyOf(), v ]));
      return valueUnused ? valUndefined() : v;
    }

    const genericMemberSet = () => {
      const key = reuse(scope, keyOf());
      const set = value => {
        if (hash == null) return builtinCall(scope, setBuiltin, [ obj, key, value ]);
        if (Prefs.ic && !runsOnce(scope) && (objectKnown == null || objectKnown === TYPES.object)) return icSet(scope, obj, key, value, icSite(scope, 8), true);
        return builtinCall(scope, setBuiltin + '_withHash', [ obj, key, value, Const(T.i32, hash) ]);
      };
      const cached = hash != null && Prefs.ic && !runsOnce(scope) && (objectKnown == null || objectKnown === TYPES.object);
      if (op === '+' && knownType(scope, getNodeType(scope, decl.right)) !== TYPES.number) return ropeMemberAppend(scope, obj, key, hash, decl.right, setBuiltin === '__Porffor_object_setStrict', set);
      // the old value of x.y op= through a read cache too, as a plain read: this.x *= s read it uncached
      const get = () => hash == null ? builtinCall(scope, '__Porffor_object_get', [ obj, key ])
        : cached ? icGet(scope, obj, key, icSite(scope, 16), true)
        : builtinCall(scope, '__Porffor_object_get_withHash', [ obj, key, Const(T.i32, hash) ]);
      return set(op === '=' ? simpleValue : compound(get()));
    };

    const arraySet = () => {
      const arr = reuse(scope, JvPtr(obj));
      const { idx, valid } = denseArrayIndexKey(scope, prop);
      const res = tmp(scope, T.jsval);
      // a hole can have an inherited setter
      emitIf(scope, decl._update && !globalThis.precompile ? Bin('&&', T.i32, valid, Call('porf_arr_has_own', [ arr, idx ], T.i32)) : valid, () => {
        let old = null;
        if (op !== '=' && globalThis.precompile) old = ArrGet(arr, idx);
        else if (op !== '=') {
          old = tmp(scope, T.jsval);
          stmt(scope, BlockStmt(collect(scope, () => assign(scope, old, arrayIndexGet(scope, arr, idx)))));
          markIndexed(scope, obj, prop, old);
        }
        const v = reuse(scope, old === null ? simpleValue : compound(old));
        if (!globalThis.precompile) includeBuiltin(scope, '__Porffor_array_askedSet');
        stmt(scope, ArrSet(arr, idx, v, 1, scope.strict || globalThis.precompile ? 0 : 1));
        if (old !== null) markIndexed(scope, obj, prop, null, coerceValue(v, T.jsval));
        assign(scope, res, nType(v) === T.jsval ? v : valNumber(v));
      }, () => assign(scope, res, genericMemberSet()));
      if (op === '=' && objectKnown === TYPES.array) markIndexed(scope, obj, prop, res, coerceValue(simpleValue, T.jsval));
      return res;
    };

    const taSet = t => () => {
      const v = reuse(scope, op === '=' ? simpleValue
        : compound(typedArrayGet(scope, obj, prop, t, as, objectKnown === t)));
      typedArraySet(scope, obj, prop, t, v, objectKnown === t);
      return nType(v) === T.jsval ? v : valNumber(v);
    };

    const taSetCall = () => {
      const v = reuse(scope, op === '=' ? simpleValue
        : compound(builtinCall(scope, '__Porffor_typedArray_getIndex', [ obj, prop ])));
      return builtinCall(scope, '__Porffor_typedArray_setIndex', [ obj, prop, v ]);
    };

    // unknown receivers inline every typed array of numbers (a game's vertex and record buffers: Float32Array,
    // Uint16Array, Int8Array... as views of one buffer), the BigInt ones share one call
    const indexedMemberSetBC = [
      [ TYPES.array, arraySet ],
      ...(sharesTypedArrays(scope, objectKnown) ? [
        ...(op === '=' && !globalThis.precompile ? [ [ TYPES.float16array, taSet(TYPES.float16array) ], [ plainTypedArrays, () => { typedArraySetAny(scope, obj, prop, reuse(scope, JvType(obj)), simpleValue); return nType(simpleValue) === T.jsval ? simpleValue : valNumber(simpleValue); } ] ]
          : numberTypedArrays.map(t => [ t, taSet(t) ])),
        [ TYPED_ARRAY_TYPES.filter(t => !numberTypedArrays.includes(t)), taSetCall ]
      ] : TYPED_ARRAY_TYPES.map(t => [ t, taSet(t) ]))
    ];

    const genericMemberSetBC = [
      [ TYPES.undefined, () => internalThrow(scope, 'TypeError', propertyErrorMessage('set', 'undefined', decl.left)) ],
      ...(objectKnownValue === null ? [ [ TYPES.object, () => {
        if (op === '=') exprStmt(scope, simpleValue);
        return internalThrow(scope, 'TypeError', propertyErrorMessage(op === '=' ? 'set' : 'read', 'null', decl.left));
      } ] ] : Prefs.d ? [ [ TYPES.object, () => {
        emitIf(scope, Bin('==', T.i32, JvPtr(obj), Const(T.u32, 0)), () => internalThrow(scope, 'TypeError', propertyErrorMessage(op === '=' ? 'set' : 'read', 'null', decl.left)));
        return genericMemberSet();
      } ] ] : []),
      [ 'default', genericMemberSet ]
    ];

    const memberSetBC = canFastComputedIndex ? [ ...indexedMemberSetBC, ...genericMemberSetBC ] : genericMemberSetBC;

    // unknown receivers outside loops share one dispatch, array stores inline except in code that runs once
    if (op === '=' && decl.left.computed && objectKnown == null && objectKnownValue !== null && (propertyKnown == null || propertyKnown === TYPES.number) &&
      (!scope.loops || scope.cold) && !globalThis.precompile && !Prefs.d && !decl._sharedDispatch) {
      const func = sharedFunc('((o, k, v) => o[k] = v)', !!scope.strict);
      if (runsOnce(scope)) {
        const res = Call(func.index, [ coerceValue(obj, T.jsval), coerceValue(prop, T.jsval), coerceValue(simpleValue, T.jsval) ], func.retType);
        if (valueUnused) {
          exprStmt(scope, res);
          return valUndefined();
        }
        return res;
      }

      const o = reuse(scope, coerceValue(obj, T.jsval)), k = reuse(scope, coerceValue(prop, T.jsval)), v = reuse(scope, coerceValue(simpleValue, T.jsval));
      const shared = () => exprStmt(scope, Call(func.index, [ o, k, v ], func.retType));
      const ot = reuse(scope, JvType(o));
      emitIf(scope, Bin('&&', T.i32, Bin('==', T.i32, ot, Const(T.i32, TYPES.array)), JvIsNum(k)), () => {
        const { idx, valid } = denseArrayIndexKey(scope, k);
        includeBuiltin(scope, '__Porffor_array_askedSet');
        emitIf(scope, valid, () => stmt(scope, ArrSet(reuse(scope, JvPtr(o)), idx, v, 1, scope.strict ? 0 : 1)), shared);
      }, scope.cold ? shared : () => {
        emitIf(scope, Bin('&&', T.i32, isPlainTypedArray(ot), JvIsNum(k)), () => typedArraySetAny(scope, o, k, ot, v), shared);
      });
      markIndexed(scope, o, k, null, v);
      return valueUnused ? valUndefined() : v;
    }

    let res;
    if (decl.left.computed && propertyKnown == null) {
      res = typeSwitch(scope, prop, null, {
        [TYPES.number]: () => typeSwitch(scope, obj, objectKnown, [ ...indexedMemberSetBC, ...genericMemberSetBC ]),
        default: () => typeSwitch(scope, obj, objectKnown, genericMemberSetBC)
      });
    } else {
      res = typeSwitch(scope, obj, objectKnown, memberSetBC);
      if (op === '=' && objectKnown == null && decl.left.computed && canFastComputedIndex) markIndexed(scope, obj, prop, res, coerceValue(simpleValue, T.jsval));
    }
    if (valueUnused) {
      exprStmt(scope, res);
      return valUndefined();
    }
    return op === '+' ? builtinCall(scope, '__Porffor_rope_flat', [ res ]) : res;
  }

  if ((type === 'ArrayPattern' || type === 'ObjectPattern') && op === '=') {
    const tmpName = '#rhs' + uniqId(scope);
    generateVarDstr(scope, 'const', tmpName, decl.right, undefined, false);
    generatePatternAssign(scope, decl.left, identNode(tmpName));
    return valueUnused ? valUndefined() : generate(scope, identNode(tmpName));
  }

  if (local === undefined) {
    if (name === 'arguments' && !scope.arrow) {
      allocVar(scope, name, false);
      setVarMetadata(scope, name, false, { kind: 'var' });

      if (valueUnused) { setLocalWithType(scope, name, false, decl.right); return valUndefined(); }
      return setLocalWithType(scope, name, false, decl.right, true);
    }

    // only allow = for this, or if in strict mode always throw
    const assignable = isIdentAssignable(scope, name, op);

    if (name in builtinVars) {
      if (scope.strict) return internalThrow(scope, 'TypeError', `Cannot assign to non-writable global ${name}`);

      // just return rhs (eg `NaN = 2`)
      return generate(scope, decl.right);
    }

    // undeclared names are global object properties (eg a = 2)
    if (globalObjectUsed && (!assignable || (lookupHoistedVar(scope, name) == null && !hasFuncWithName(name)))) {
      if (!assignable) exprStmt(scope, globalGet(scope, name));
      if (op === '=') return builtinCall(scope, '__Porffor_object_set_withHash', [ generate(scope, identNode('globalThis')), makeString(scope, name), generate(scope, decl.right), globalHash(scope, name) ]);
      return generate(scope, { ...decl, left: memberNode(identNode('globalThis'), identNode(name)) }, undefined, valueUnused);
    }
    if (!assignable) return internalThrow(scope, 'ReferenceError', `${unhackName(name)} is not defined`);

    generateVarDstr(scope, 'var', name, decl.right, undefined, true);
    return valueUnused ? valUndefined() : generate(scope, decl.left);
  }

  if (local.metadata?.kind === 'const') return internalThrow(scope, 'TypeError', `Cannot assign to constant variable ${unhackName(name)}`);

  if (op === '=') {
    if (valueUnused) { setLocalWithType(scope, name, isGlobal, decl.right); return valUndefined(); }
    return setLocalWithType(scope, name, isGlobal, decl.right, true);
  }

  // compound assignment: left @= right -> left = left @ right
  const now = isGlobal ? Global(name, globals[name]?.type ?? T.jsval) : Local(name, scope.locals[name]?.type ?? T.jsval);
  let cur = readBeforeRight(scope, now, decl.right, decl.left), right = null;
  const appended = op === '+' && decl.left._resolvedVariable?.node._appended;
  // (what the right side stores may be of another type)
  const leftType = getType(scope, name), resultType = getNodeType(scope, decl);
  if (appended && cur !== now && nType(cur) === T.jsval) [ cur, right ] = heldBefore(scope, cur, () => generateOperand(scope, decl.right, as));
  const rightType = getNodeType(scope, decl.right);
  right ??= generateOperand(scope, decl.right, as);
  const newVal = appended
    ? appendOp(scope, cur, right, leftType, rightType)
    : performOp(scope, op, cur, right, leftType, rightType);
  const value = setLocalWithType(scope, name, isGlobal, newVal, !valueUnused, resultType);
  if (valueUnused) return valUndefined();
  return appended ? sealAppended(decl.left, value) : value;
};

// without these the global object can't be observed, so undeclared names stay static globals
let globalObjectUsed;
const usesGlobalObject = (node, top) => {
  if (!node || typeof node !== 'object') return false;
  if (Array.isArray(node)) {
    for (let i = 0; i < node.length; i++) if (usesGlobalObject(node[i], top)) return true;
    return false;
  }
  if (node.type === 'ThisExpression') return top;
  if (node.type === 'Identifier') return node.name === 'globalThis' || node.name === 'Function';
  if (node.type === 'WithStatement' || node._evalParsed || (node.operator === 'delete' && node.argument.type === 'Identifier')) return true;
  // an unread capture (var global = this) observes nothing
  if (node.type === 'VariableDeclarator' && node.id._refs === 0 && node.init?.type === 'ThisExpression') return false;
  const inner = top && node.type !== 'FunctionDeclaration' && node.type !== 'FunctionExpression' && node.type !== 'ClassBody';
  for (const k in node) if (k[0] !== '_' && usesGlobalObject(node[k], inner)) return true;
  return false;
};

// an assigned class declaration becomes let K = class K {}, K inside stays the class
const letAssignedClasses = program => {
  const assigned = new Set();
  const scan = node => {
    if (!node || typeof node !== 'object') return;
    if (Array.isArray(node)) { for (let i = 0; i < node.length; i++) scan(node[i]); return; }
    if (node.type === 'AssignmentExpression' && node.left.type === 'Identifier') assigned.add(node.left.name);
    if (node.type === 'UpdateExpression' && node.argument.type === 'Identifier') assigned.add(node.argument.name);
    for (const k in node) if (k[0] !== '_') scan(node[k]);
  };
  scan(program);
  if (assigned.size === 0) return;

  const asLet = x => x?.type === 'ClassDeclaration' && assigned.has(x.id?.name) && !x.decorators?.length ? {
    type: 'VariableDeclaration', kind: 'let', start: x.start, end: x.end, _unit: x._unit,
    declarations: [ { type: 'VariableDeclarator', start: x.start, end: x.end, id: { ...x.id }, init: { ...x, type: 'ClassExpression' } } ]
  } : x;
  const rewrite = node => {
    if (!node || typeof node !== 'object' || node.type === 'ExportDefaultDeclaration') return;
    for (const k in node) {
      if (k[0] === '_') continue;
      const v = node[k];
      if (Array.isArray(v)) for (let i = 0; i < v.length; i++) rewrite(v[i] = asLet(v[i]));
        else if (v && typeof v === 'object') rewrite(node[k] = asLet(v));
    }
  };
  rewrite(program);
};

// with or direct eval anywhere, and where code can suspend
const scanDynamicScope = node => {
  if (!node || typeof node !== 'object') return;
  if (Array.isArray(node)) { for (let i = 0; i < node.length; i++) scanDynamicScope(node[i]); return; }
  if (node.type === 'WithStatement' || node._evalParsed || (node.type === 'CallExpression' && node.callee.type === 'Identifier' && node.callee.name === 'eval')) dynamicScope = true;
  if (node.type === 'YieldExpression' || node.type === 'AwaitExpression' || (node.type === 'ForOfStatement' && node.await)) suspendAt.push(node.start);
  for (const k in node) if (k[0] !== '_') scanDynamicScope(node[k]);
};

const globalHash = (scope, name) => {
  const hash = ctHash({ property: { name } });
  return hash != null ? Const(T.i32, hash) : builtinCall(scope, '__Porffor_object_hash', [ makeString(scope, name) ], T.i32);
};
const globalGet = (scope, name) => builtinCall(scope, '__Porffor_global_get', [ makeString(scope, name), globalHash(scope, name) ]);

const ifIdentifierErrors = (scope, decl) => {
  if (decl.type === 'Identifier') {
    if (decl._resolvedBinding || decl._closureFunc || (!decl._skipClosureOwnLocals && scope.closureOwnLocals?.[decl.name])) return false;
    if (lookup(scope, decl.name, true, true, decl.start != null && !globalThis.precompile) == null) return true;
  }

  return false;
};

const generateUnary = (scope, decl) => {
  // numeric value of the argument (ToNumeric), skipping the call if already a number
  const toNumeric = () => {
    if (knownType(scope, getNodeType(scope, decl.argument)) === TYPES.number) return generate(scope, decl.argument);
    // where an unknown is no BigInt, ToNumber: it throws on one
    if (numbersOnly(scope)) {
      const value = reuse(scope, coerceValue(generate(scope, decl.argument), T.jsval));
      return Select(JvIsNum(value), value, valNumber(numValue(builtinCall(scope, '__ecma262_ToNumber', [ value ]))));
    }
    // a number is its own ToNumeric: the call only for anything else, as generateUpdate has it (-v[0] in a physics
    // engine's loop was a call into the builtin for every number negated)
    if (!globalThis.precompile) {
      const value = reuse(scope, coerceValue(generate(scope, decl.argument), T.jsval));
      return Select(JvIsNum(value), value, coerceValue(builtinCall(scope, '__ecma262_ToNumeric', [ value ]), T.jsval));
    }
    return generate(scope, { type: 'CallExpression', callee: { type: 'Identifier', name: '__ecma262_ToNumeric' }, arguments: [ decl.argument ] });
  };

  switch (decl.operator) {
    case '+':
      if (knownType(scope, getNodeType(scope, decl.argument)) === TYPES.number) return generate(scope, decl.argument);
      if (!globalThis.precompile && numberElement(scope, decl.argument)) return generateOperand(scope, decl.argument, T.f64);
      return generate(scope, { type: 'CallExpression', callee: { type: 'Identifier', name: '__ecma262_ToNumber' }, arguments: [ decl.argument ] });

    case '-':
      if (decl.prefix && decl.argument.type === 'Literal') {
        if (decl.argument.bigint != null)
          return generate(scope, { type: 'Literal', bigint: `-${decl.argument.bigint}` });
        if (typeof decl.argument.value === 'number')
          return generate(scope, { type: 'Literal', value: -decl.argument.value });
      }
      if (!globalThis.precompile && numberElement(scope, decl.argument)) return valNumber(Un('neg', T.f64, numValue(generateOperand(scope, decl.argument, T.f64))));
      {
        const argType = knownType(scope, getNodeType(scope, decl.argument));
        if (argType === TYPES.bigint) return builtinCall(scope, '__Porffor_bigint_arith', [ Const(T.i32, 1), Const(T.f64, 0), generate(scope, decl.argument) ]);
        if (argType == null && unknownMayBeBigInt(scope)) {
          const v = reuse(scope, coerceValue(toNumeric(), T.jsval));
          const out = tmp(scope, T.jsval);
          emitBigIntIf(scope, Bin('==', T.i32, JvType(v), Const(T.i32, TYPES.bigint)),
            () => assign(scope, out, builtinCall(scope, '__Porffor_bigint_arith', [ Const(T.i32, 1), Const(T.f64, 0), v ])),
            () => assign(scope, out, Box(Un('neg', T.f64, JvNum(v)), Const(T.i32, TYPES.number))));
          return out;
        }
      }
      return Box(Un('neg', T.f64, numValue(toNumeric())), Const(T.i32, TYPES.number));

    case '~': {
      // ~x is -x - 1n for BigInts
      const bigNot = v => builtinCall(scope, '__Porffor_bigint_arith', [ Const(T.i32, 1), builtinCall(scope, '__Porffor_bigint_arith', [ Const(T.i32, 1), Const(T.f64, 0), v ]), Const(T.f64, 1) ]);
      const numNot = v => Box(Convert(T.f64, Un('~', T.i32, Convert(T.i32, toUint32(scope, v), CONVERT_RANGE_KNOWN | CONVERT_SIGNED)), CONVERT_SIGNED), Const(T.i32, TYPES.number));
      const argType = knownType(scope, getNodeType(scope, decl.argument));
      if (argType === TYPES.bigint) return bigNot(generate(scope, decl.argument));
      if (argType == null && unknownMayBeBigInt(scope)) {
        const v = reuse(scope, coerceValue(toNumeric(), T.jsval));
        const out = tmp(scope, T.jsval);
        emitBigIntIf(scope, Bin('==', T.i32, JvType(v), Const(T.i32, TYPES.bigint)),
          () => assign(scope, out, bigNot(v)),
          () => assign(scope, out, numNot(JvNum(v))));
        return out;
      }
      return numNot(numValue(toNumeric()));
    }

    case '!': {
      const arg = decl.argument;
      mayLack(arg);
      // opt: !!x -> is x truthy
      if (arg.type === 'UnaryExpression' && arg.operator === '!')
        return Box(truthy(scope, generate(scope, mayLack(arg.argument)), getNodeType(scope, arg.argument)), Const(T.i32, TYPES.boolean));
      return Box(falsy(scope, generate(scope, arg), getNodeType(scope, arg)), Const(T.i32, TYPES.boolean));
    }

    case 'void':
      exprStmt(scope, generate(scope, decl.argument));
      return valUndefined();

    case 'delete': {
      // a short-circuited delete o?.a is true
      if (decl.argument.type === 'ChainExpression' && decl.argument.expression.type === 'MemberExpression') {
        const res = generateChain(scope, { ...decl.argument, expression: { ...decl, argument: decl.argument.expression } });
        emitIf(scope, Bin('==', T.i32, JvType(res), Const(T.i32, TYPES.undefined)), () => assign(scope, res, valBool(true)));
        return res;
      }
      if (decl.argument.type === 'MemberExpression') {
        const object = decl.argument.object;
        if (object.type === 'Super') return internalThrow(scope, 'ReferenceError', 'Cannot delete super property');
        // script vars and functions are non-configurable
        const globalName = globalThisBindingName(scope, decl.argument);
        if (globalName && scriptVariables?.[globalName]?.kind === 'var' && !scriptVariables[globalName].inEval) return scope.strict ? internalThrow(scope, 'TypeError', `Cannot delete property '${globalName}' of #<Object>`) : valBool(false);

        const property = getProperty(decl.argument);
        const obj = reuse(scope, generate(scope, object));
        if (decl.argument.optional) emitIf(scope, nullish(scope, obj, knownType(scope, getNodeType(scope, object))), () => {
          assign(scope, scope.chainRes, valUndefined());
          stmt(scope, Break(scope.chainLabel));
        });
        const key = decl.argument.computed ? builtinCall(scope, '__ecma262_ToPropertyKey', [ generate(scope, property) ]) : generate(scope, property);
        return builtinCall(scope, scope.strict ? '__Porffor_object_deleteStrict' : '__Porffor_object_delete', [ obj, key ]);
      }

      // sloppy delete of an unresolvable name deletes a global object property
      if (globalObjectUsed && !scope.strict && ifIdentifierErrors(scope, decl.argument)) return generate(scope, { ...decl, argument: memberNode(identNode('globalThis'), identNode(decl.argument.name)) });
      let toReturn = true, toGenerate = true;
      if (decl.argument.type === 'Identifier') {
        if (ifIdentifierErrors(scope, decl.argument)) { toReturn = true; toGenerate = false; }
        else toReturn = false;
      }
      if (toGenerate) exprStmt(scope, generate(scope, decl.argument));
      return valBool(toReturn);
    }

    case 'typeof': {
      if (ifIdentifierErrors(scope, decl.argument)) return globalObjectUsed ? generate(scope, { ...decl, argument: memberNode(identNode('globalThis'), identNode(decl.argument.name)) }) : makeString(scope, 'undefined');

      const arg = reuse(scope, generate(scope, decl.argument));
      return typeSwitch(scope, arg, knownType(scope, getNodeType(scope, decl.argument)), [
        [ TYPES.number, () => makeString(scope, 'number') ],
        [ TYPES.boolean, () => makeString(scope, 'boolean') ],
        [ [ TYPES.string, TYPES.bytestring ], () => makeString(scope, 'string') ],
        [ TYPES.undefined, () => makeString(scope, 'undefined') ],
        [ TYPES.function, () => makeString(scope, 'function') ],
        [ TYPES.symbol, () => makeString(scope, 'symbol') ],
        [ TYPES.bigint, () => makeString(scope, 'bigint') ],
        [ TYPES.proxy, () => builtinCall(scope, '__Porffor_proxy_typeof', [ arg ]) ],

        [ 'default', () => makeString(scope, 'object') ]
      ]);
    }
  }
};

const generateUpdate = (scope, decl, valueUnused = false) => {
  if (decl.argument.type === 'Identifier' && decl.argument._resolvedVariable?.kind === 'const') {
    exprStmt(scope, generate(scope, decl.argument));
    return internalThrow(scope, 'TypeError', `Cannot assign to constant variable ${unhackName(decl.argument.name)}`);
  }
  if (decl.argument.type === 'Identifier' && (decl.argument._closureFunc || scope.closureOwnLocals?.[decl.argument.name])) {
    return generateUpdate(scope, {
      ...decl,
      argument: closureEnvNode(scope, decl.argument.name, decl.argument._closureFunc ?? scope.ast)
    }, valueUnused);
  }

  const { name } = decl.argument;
  if (decl.argument._tdzCheck) tdzCheck(scope, name);
  const [ local, isGlobal ] = lookupName(scope, name);
  if (local?.metadata?.kind === 'const') return internalThrow(scope, 'TypeError', `Cannot assign to constant variable ${unhackName(name)}`);
  if (local != null) {
    // fast path: a local/global. todo: not as compliant as the slow path (non-numbers)
    const ref = isGlobal ? Global(name, globals[name]?.type ?? T.jsval) : Local(name, scope.locals[name]?.type ?? T.jsval);
    const inc = v => Bin(decl.operator === '++' ? '+' : '-', T.f64, numValue(v), Const(T.f64, 1));
    // ints step as ints, saturating
    const intLimit = nType(ref) === T.i32 ? (decl.operator === '++' ? 2147483647 : -2147483648) : (decl.operator === '++' ? 4294967295 : 0);
    const incForRef = v => nType(ref) === T.jsval ? valNumber(inc(v))
      : nType(ref) === T.f64 ? inc(v)
      : isWide(ref) ? Bin(decl.operator === '++' ? '+' : '-', T.i64, v, Const(T.i64, 1))
      : nType(ref) !== T.i32 && nType(ref) !== T.u32 && nType(ref) !== T.ptr ? Convert(nType(ref), inc(v), 0)
      : Select(Bin('==', nType(ref), v, Const(nType(ref), intLimit)), v, Bin(decl.operator === '++' ? '+' : '-', nType(ref), v, Const(nType(ref), 1)));

    const argType = knownType(scope, getNodeType(scope, decl.argument));
    if (nType(ref) === T.jsval && argType !== TYPES.number) {
      if (argType !== TYPES.bigint) emitIf(scope, Bin('!=', T.i32, JvType(ref), Const(T.i32, TYPES.number)),
        () => assign(scope, ref, numbersOnly(scope) ? valNumber(numValue(builtinCall(scope, '__ecma262_ToNumber', [ ref ]))) : builtinCall(scope, '__ecma262_ToNumeric', [ ref ])));
      const stepBig = v => builtinCall(scope, '__Porffor_bigint_binop', [ Const(T.i32, decl.operator === '++' ? 0 : 1), v, generate(scope, { type: 'Literal', bigint: '1' }) ]);
      const update = (big, wantOld) => {
        const old = wantOld ? tmp(scope, T.jsval, ref) : ref;
        assign(scope, ref, big ? stepBig(old) : incForRef(old));
        return old;
      };
      const wantOld = !decl.prefix && !valueUnused;
      if (argType === TYPES.bigint) {
        const old = update(true, wantOld);
        setType(scope, name, TYPES.bigint);
        return valueUnused ? valUndefined() : wantOld ? old : ref;
      }
      if (argType == null && unknownMayBeBigInt(scope)) {
        const out = tmp(scope, T.jsval);
        emitBigIntIf(scope, Bin('==', T.i32, JvType(ref), Const(T.i32, TYPES.bigint)),
          () => assign(scope, out, update(true, wantOld)),
          () => assign(scope, out, wantOld ? valNumber(update(false, true)) : update(false, false)));
        setType(scope, name, null);
        return valueUnused ? valUndefined() : out;
      }
    }
    setType(scope, name, TYPES.number);

    if (!decl.prefix && !valueUnused) {
      const old = tmp(scope, nType(ref), ref);
      assign(scope, ref, incForRef(old));
      return valNumber(old);
    }

    assign(scope, ref, incForRef(ref));
    return valueUnused ? valUndefined() : valNumber(ref);
  }

  let target = decl.argument;
  if (target.type === 'MemberExpression') {
    target = bindMemberTarget(scope, target, '#update', true);
  }

  let tmpName, one = { type: 'Literal', value: 1 };
  if (unknownMayBeBigInt(scope)) {
    // ToNumeric, then step by 1n for bigints
    const old = tmp(scope, T.jsval);
    tmpName = old[N_A];
    // a number is its own ToNumeric: the call only for anything else
    const value = reuse(scope, coerceValue(generate(scope, target), T.jsval));
    assign(scope, old, Select(JvIsNum(value), value, coerceValue(builtinCall(scope, '__ecma262_ToNumeric', [ value ]), T.jsval)));
    one = {
      type: 'ConditionalExpression',
      test: { type: 'BinaryExpression', operator: '===', left: { type: 'UnaryExpression', operator: 'typeof', prefix: true, argument: identNode(tmpName) }, right: { type: 'Literal', value: 'bigint' } },
      consequent: { type: 'Literal', bigint: '1' },
      alternate: one
    };
  } else {
    tmpName = tmp(scope, T.f64)[N_A];
    addVarMetadata(scope, tmpName, false, { type: TYPES.number });
    setLocalWithType(scope, tmpName, false, { type: 'UnaryExpression', operator: '+', prefix: true, argument: target }, false, TYPES.number);
  }

  const assignNode = {
    type: 'AssignmentExpression',
    _update: true,
    operator: '=',
    left: target,
    right: {
      type: 'BinaryExpression',
      operator: decl.operator[0],
      left: { type: 'Identifier', name: tmpName },
      right: one
    }
  };

  if (decl.prefix) return generate(scope, assignNode, undefined, valueUnused);
  genStmt(scope, assignNode);
  return valueUnused ? valUndefined() : generate(scope, identNode(tmpName));
};

const inferBranchAssigned = [];
const inferBranchStart = scope => {
  scope.inferTree ??= [ Object.create(null) ];
  inferBranchAssigned.push(new Set());
  scope.inferTree.push(Object.create(null));
};

const inferBranchEnd = scope => {
  const assigned = inferBranchAssigned.pop();
  scope.inferTree.pop();

  for (const name of assigned) {
    for (const tree of scope.inferTree) {
      if (name in tree) tree[name] = null;
    }
  }
};

const inferBranchElse = scope => {
  // todo/opt: at end of else, find inferences in common and keep them?
  inferBranchEnd(scope);
  inferBranchStart(scope);
};

const inferLoopPrev = [];
const inferLoopAssigned = [];
const inferLoopStart = scope => {
  scope.inferTree ??= [ Object.create(null) ];
  inferLoopPrev.push(scope.inferLoopStart);
  inferLoopAssigned.push(new Set());
  scope.inferLoopStart = scope.inferTree.length;
  scope.inferTree.push(Object.create(null));
};

const inferLoopEnd = scope => {
  const assigned = inferLoopAssigned.pop();
  scope.inferLoopStart = inferLoopPrev.pop();
  scope.inferTree.pop();

  for (const name of assigned) {
    for (const tree of scope.inferTree) {
      if (name in tree) tree[name] = null;
    }
  }
};

const generateLoopBinding = (scope, left, valNode) => {
  if (left.type === 'VariableDeclaration') generateVarDstr(scope, left.kind, left.declarations[0]?.id ?? left, valNode, undefined, scope.topLevel);
  else generatePatternAssign(scope, left, valNode);
};

const getComptimeFlag = (scope, node) => {
  if (!globalThis.precompile || node?.type !== 'TaggedTemplateExpression') return null;

  if (node.tag.name !== '__Porffor_comptime_flag') return null;

  const { quasis, expressions } = node.quasi;
  let out = quasis[0].value.raw;
  for (let i = 0; i < expressions.length; i++) {
    const value = knownValue(expressions[i]);
    if (value === unknownValue) return null;
    out += value + quasis[i + 1].value.raw;
  }

  return out;
};

const generateIf = (scope, decl) => {
  const comptimeFlag = getComptimeFlag(scope, decl.test);
  if (comptimeFlag) {
    const [ kind, value ] = comptimeFlag.split('.');

    inferBranchStart(scope);
    const then = collect(scope, () => genStmt(scope, decl.consequent));
    if (decl.alternate) inferBranchElse(scope);
    const els = decl.alternate ? collect(scope, () => genStmt(scope, decl.alternate)) : [];
    inferBranchEnd(scope);

    stmt(scope, { __porfComptimeFlag: [ kind, kind === 'hasType' ? TYPES[value] : value, then, els ] });
    return valUndefined();
  }

  emitIf(scope, condOf(scope, decl.test), () => genStmt(scope, decl.consequent), decl.alternate && (() => genStmt(scope, decl.alternate)));
  return valUndefined();
};

const generateConditional = (scope, decl) => {
  const cond = condOf(scope, decl.test);
  const resType = getNodeType(scope, decl) === TYPES.number ? T.f64 : T.jsval;
  const res = tmp(scope, resType);

  emitIf(scope, cond,
    () => assign(scope, res, coerceValue(generate(scope, decl.consequent), resType)),
    () => assign(scope, res, coerceValue(generate(scope, decl.alternate), resType)));
  return resType === T.f64 ? valNumber(res) : res;
};

// types from before a loop only hold in it while its writes keep them
const inferLoopWrites = (scope, loop) => {
  let changed;
  do {
    changed = false;
    for (const [ node, value ] of loop._loopWrites ?? []) {
      const name = node.name ?? node.id.name;
      for (const tree of scope.topLevel ? [ ...scope.inferTree, globalInfer ] : scope.inferTree) {
        if (tree[name] == null || (value && getNodeType(scope, value) === tree[name])) continue;
        tree[name] = null;
        changed = true;
      }
    }
  } while (changed);
};

// L: the label a break goes to
const genLoop = (scope, decl, type, L = fresh(scope)) => {
  if (type === 'for' && decl.init) genStmt(scope, decl.init);

  scope.inferTree ??= [ Object.create(null) ];
  inferLoopWrites(scope, decl);
  let cond = null;
  const condStmts = [];
  if (decl.test) {
    scope.blockStack.push(condStmts);
    try { cond = condOf(scope, decl.test); }
    finally { scope.blockStack.pop(); }
  }

  inferLoopWrites(scope, decl);
  // may not run
  scope.inferTree.push(Object.create(null));
  const updateStmts = type === 'for' && decl.update ? collect(scope, () => genStmt(scope, decl.update)) : [];
  scope.inferTree.pop();
  // (its fast way comes back to before the test and before the update)
  const { way } = scope, head = way && BlockStmt([], freshRare(scope)), next = way && BlockStmt([], freshRare(scope));
  if (way) way.loops.set(decl.body, { head, next });
  const testInBody = condStmts.length > 0 || type === 'dowhile' || !!way && cond !== null;
  const updateInClause = !way && type === 'for' && (updateStmts.length === 0 || (updateStmts.length === 1 &&
    (nKind(updateStmts[0]) === K.Assign || nType(updateStmts[0]) !== T.none)));
  const bodyUpdate = type === 'for' && !updateInClause;

  const C = bodyUpdate || type === 'dowhile' || way ? fresh(scope) : null;
  const d = { type, brk: L, cont: C ?? L, contViaBreak: C != null };
  consumePendingLabels(scope, d);
  depth.push(d);
  inferLoopStart(scope);

  const testBreak = () => {
    for (const s of condStmts) stmt(scope, s);
    emitIf(scope, Un('!', T.i32, cond), () => stmt(scope, Break(L)));
  };
  const userBody = () => C != null
    ? stmt(scope, BlockStmt(collect(scope, () => genStmt(scope, decl.body)), C))
    : genStmt(scope, decl.body);

  const body = collect(scope, () => {
    if (type === 'dowhile') {
      userBody();
      if (way) stmt(scope, next);
      testBreak();
    } else {
      if (way) stmt(scope, head);
      if (testInBody) testBreak();
      userBody();
      if (way) stmt(scope, next);
      if (bodyUpdate) for (const s of updateStmts) stmt(scope, s);
    }
  });

  inferLoopEnd(scope);
  depth.pop();
  stmt(scope, Loop(testInBody ? null : cond, updateInClause ? (updateStmts[0] ?? null) : null, body, L));
  return valUndefined();
};

// A small loop that counts through values of unknown type, all of them only used as lists of numbers and none assigned
// there, is made twice: for Float32Arrays (a game's particles), whose data and length it then holds, and for anything
// else (PORF_NO_FLOAT_LOOPS)
let namesFloat32 = false;
const FLOAT_LOOP_NOT = new Set([ 'ForStatement', 'WhileStatement', 'DoWhileStatement', 'ForOfStatement', 'ForInStatement', 'ClassDeclaration', 'ClassExpression', 'TryStatement', 'WithStatement', 'LabeledStatement', 'SwitchStatement',
  'YieldExpression', 'AwaitExpression', 'TaggedTemplateExpression', 'ImportExpression' ]);
const NUMBER_OPERATORS = new Set([ '+', '-', '*', '/', '%', '**', '<', '<=', '>', '>=', '&', '|', '^', '<<', '>>', '>>>' ]);
const float32Names = (scope, decl) => {
  const lists = new Map(), objects = new Set(), taken = new Map();
  let left = 200;
  const isNumber = x => x.type === 'Literal' ? typeof x.value === 'number' : x.type === 'UnaryExpression' ? x.operator === '-' || x.operator === '+' || x.operator === '~'
    : x.type === 'BinaryExpression' ? NUMBER_OPERATORS.has(x.operator) && x.operator[0] !== '<' && x.operator[0] !== '>' || x.operator === '<<' || x.operator.startsWith('>>')
    : getNodeType(scope, x) === TYPES.number;
  const walk = (x, up, key) => {
    if (x == null || typeof x !== 'object') return true;
    if (Array.isArray(x)) return x.every(y => walk(y, up, key));
    if (--left < 0 || FLOAT_LOOP_NOT.has(x.type) || isFuncType(x.type)) return false;
    if (x.type === 'MemberExpression' && x.object.type === 'Identifier') {
      if (!x.computed) objects.add(x.object.name);
      else {
        const o = x.object;
        // read or stored as a number, or not known to be
        const number = up.type === 'BinaryExpression' ? NUMBER_OPERATORS.has(up.operator) : up.type === 'UnaryExpression' || up.type === 'UpdateExpression' ? true
          : up.type === 'AssignmentExpression' && key === 'left' ? up.operator !== '=' && NUMBER_OPERATORS.has(up.operator.slice(0, -1)) || up.operator === '=' && isNumber(up.right) : false;
        if (up.type === 'VariableDeclarator' && up.id.type === 'Identifier') taken.set(up.id.name, o.name);
        if (up.type === 'MemberExpression' && key === 'object' || up.type === 'CallExpression' && key === 'callee') objects.add('[' + o.name);
        const e = lists.get(o.name) ?? { o, numbers: 0 };
        if (number) e.numbers++;
        lists.set(o.name, e);
        return walk(x.property, x, 'property');
      }
      return true;
    }
    for (const k in x) if (k[0] !== '_' && !walk(x[k], x, k)) return false;
    return true;
  };
  if (!walk(decl.test, decl, 'test') || !walk(decl.update, decl, 'update') || !walk(decl.body, decl, 'body')) return null;
  const written = [ writtenVars(decl.test), writtenVars(decl.update), writtenVars(decl.body) ];
  const names = [];
  for (const [ name, { o, numbers } ] of lists) {
    if (getNodeType(scope, o) != null) continue;
    // an element that is no number: no Float32Array either
    if (objects.has('[' + name) || [ ...taken ].some(([ x, from ]) => from === name && objects.has(x))) return null;
    const plain = scope.locals[name]?.type === T.jsval && !o._closureFunc && !scope.closureOwnLocals?.[name] && !o._tdz && !o._tdzCheck && !o._withs && !written.some(x => x?.has(name));
    if (plain && numbers > 0) names.push(name);
  }
  return names.length > 0 && names.length <= 6 ? names : null;
};
const genFloatLoop = (scope, decl) => {
  if (globalThis.precompile || !namesFloat32 || Prefs.d || !decl.test || pendingLabels.length > 0 || scope.loopTypes || scope.way || process.env.PORF_NO_FLOAT_LOOPS) return null;
  if (decl.init) genStmt(scope, decl.init);
  const loop = { ...decl, init: null }, names = float32Names(scope, loop);
  if (names === null) return genLoop(scope, loop, 'for');
  typeUsed(scope, TYPES.float32array);
  // -1: a view that works its length out, which takes a call. A view stays what it was made as
  const fits = x => Bin('&&', T.i32, Bin('==', T.i32, JvType(local(scope, x, T.jsval)), Const(T.i32, TYPES.float32array)), Bin('!=', T.i32, LenGet(JvPtr(local(scope, x, T.jsval))), Const(T.i32, -1)));
  emitIf(scope, names.map(fits).reduce((a, b) => Bin('&&', T.i32, a, b)), () => {
    scope.loopTypes = new Map(names.map(x => [ x, TYPES.float32array ]));
    try { genLoop(scope, loop, 'for'); } finally { scope.loopTypes = null; }
  }, () => genLoop(scope, loop, 'for'));
  return valUndefined();
};

// Runs of statements that only compute with numbers, elements and fields (a cross product, a matrix product, a vector's
// add) are made once more, behind one test of all they need: every list an array, or a typed array of one kind, and long
// enough, every object of the shape seen before, every element and field used a number, and every other variable.
// There they are arithmetic on doubles with nothing left to ask. Numbers are all such a run stores, and only where there
// were numbers (or into a list), so what was tested holds to its end, whichever lists and objects are one or overlap.
// The statements as they are otherwise made are the other way.
// A loop whose body is such a run is one as well (genNumberLoop): what no turn changes is asked before it, the rest at
// the start of each turn, when the ordinary loop can still go on from there
const RUN_MATH = { sqrt: 1, abs: 1, floor: 1, ceil: 1, trunc: 1 };
// (porf_math_<name>, and how many arguments)
const RUN_MANY = new Set([ 'max', 'min' ]);
const RUN_LIBM = { max: 2, min: 2, atan2: 2, pow: 2, sin: 1, cos: 1, tan: 1, asin: 1, acos: 1, atan: 1, exp: 1, log: 1 };
const runMath = x => x.type === 'CallExpression' && x.callee.type === 'Identifier' && x.callee.name.startsWith('__Math_') && !x.callee._resolvedVariable && !x.optional ? x.callee.name.slice(7) : '';
const NUMBERLIKE = new Set([ 'Literal', 'Identifier', 'MemberExpression', 'UnaryExpression', 'BinaryExpression', 'ConditionalExpression' ]);
const RUN_COMPARE = new Set([ '<', '>', '<=', '>=', '==', '!=', '===', '!==' ]);
const RUN_EQUAL = new Set([ '==', '!=', '===', '!==' ]);
const RUN_BITS = new Set([ '&', '|', '^', '<<', '>>', '>>>' ]);
// what a list is where nothing tells which kind it is
const RUN_LISTS = [ TYPES.array, TYPES.float32array, TYPES.float64array ];
const isRunList = t => t === TYPES.array || typedArrayElements[t] != null && typedArrayElements[t][0] !== 'i64' && t !== TYPES.float16array;
// how a field is used: RUN_TRUTH: only whether it is true or there is asked, whatever it is; RUN_FLAG: a boolean is stored
const RUN_READ = 1, RUN_WRITE = 2, RUN_PLACE = 4, RUN_TRUTH = 8, RUN_FLAG = 16;
const runLeaves = x => x.type === 'ReturnStatement' || x.type === 'BreakStatement' || x.type === 'ContinueStatement' || x.type === 'BlockStatement' && x.body.some(runLeaves);
let namesFloat64 = false;
// Infinity, Number.MAX_VALUE, Math.PI
const runConstant = x => {
  if (x.type !== 'Identifier' || x._resolvedVariable || x._withs || x._taken) return null;
  const v = x.name === 'Infinity' ? Infinity : x.name === 'NaN' ? NaN : x.name.startsWith('__Number_') ? Number[x.name.slice(9)] : x.name.startsWith('__Math_') ? Math[x.name.slice(7)] : null;
  return typeof v === 'number' ? v : null;
};
// undefined, void 0, null
const isNothing = x => x.type === 'Identifier' ? x.name === 'undefined' && !x._resolvedVariable : x.type === 'Literal' ? x.value === null && !x.regex && !x.bigint : x.type === 'UnaryExpression' && x.operator === 'void' && x.argument.type === 'Literal';
// a, this.a, a.b: as text
const pathText = x => x.type === 'ThisExpression' ? 'this' : x.type === 'Identifier' ? x.name : x.type === 'MemberExpression' && !x.computed && x.property.type === 'Identifier' ? `${pathText(x.object)}.${x.property.name}` : '?';
const conjuncts = x => x.type === 'LogicalExpression' && x.operator === '&&' ? [ ...conjuncts(x.left), ...conjuncts(x.right) ] : [ x ];

// ---- statements written so that each does one thing: out[k++] = a[i++] is out[k] = a[i]; i++; k++;
const stepOf = (argument, operator, prefix = false) => ({ type: 'ExpressionStatement', expression: { type: 'UpdateExpression', operator, prefix, argument } });
const isSteady = x => x.type === 'Identifier' || x.type === 'ThisExpression' || x.type === 'MemberExpression' && !x.computed && !x.optional && isSteady(x.object);
// the ++ and -- within an expression that are always done, where nothing else in it reads or stores what they step (by any
// name): [ it with their values, those done before, those after ], or null
const unstepped = (x, all = x) => {
  const before = [], after = [];
  let fine = true;
  const go = (y, sure) => {
    if (!y || typeof y !== 'object' || !fine) return y;
    if (Array.isArray(y)) { const l = y.map(z => go(z, sure)); return l.some((z, i) => z !== y[i]) ? l : y; }
    switch (y.type) {
      case 'UpdateExpression': {
        fine = sure && isSteady(y.argument) && !conflict(touches(y), touches(all, null, null, y));
        (y.prefix ? before : after).push(stepOf(y.argument, y.operator, true));
        return y.argument;
      }
      case 'AssignmentExpression': case 'SequenceExpression': if (y !== all) { fine = false; return y; } break;
      case 'FunctionExpression': case 'ArrowFunctionExpression': case 'ClassExpression': case 'YieldExpression': case 'AwaitExpression': return y;
    }
    const some = y.type === 'LogicalExpression' ? [ 'left' ] : y.type === 'ConditionalExpression' ? [ 'test' ] : [];
    let out = y;
    for (const k of [ 'left', 'right', 'argument', 'object', 'property', 'test', 'consequent', 'alternate', 'arguments', 'callee', 'init' ]) {
      if (!y[k] || typeof y[k] !== 'object' || k === 'property' && !y.computed) continue;
      const z = go(y[k], sure && (some.length === 0 || some.includes(k)));
      if (z !== y[k]) { if (out === y) out = { ...y }; out[k] = z; }
    }
    return out;
  };
  const without = go(x, true);
  return fine ? [ without, before, after ] : null;
};
const hasStep = x => find(x, y => y.type === 'UpdateExpression').length > 0;
const blockOf = list => list.length === 1 && list[0].type !== 'VariableDeclaration' ? list[0] : { type: 'BlockStatement', body: list };
const apart = x => {
  switch (x?.type) {
    case 'BlockStatement': { const body = x.body.flatMap(apart); return body.length === x.body.length && body.every((y, i) => y === x.body[i]) ? [ x ] : [ { ...x, body } ]; }
    case 'IfStatement': {
      const yes = apart(x.consequent), no = x.alternate ? apart(x.alternate) : null, [ test, before, after ] = hasStep(x.test) ? unstepped(x.test) ?? [ x.test, [], [] ] : [ x.test, [], [] ];
      if (after.length > 0) return [ x ];
      return test === x.test && yes.length === 1 && yes[0] === x.consequent && (no === null || no.length === 1 && no[0] === x.alternate) ? [ x ]
        : [ ...before, { ...x, test, consequent: blockOf(yes), alternate: no && blockOf(no) } ];
    }
    case 'VariableDeclaration': {
      if (x.kind === 'using' || !x.declarations.some(d => d.init && hasStep(d.init))) return [ x ];
      return x.declarations.flatMap(d => {
        const y = d.init ? unstepped(d.init) : [ null, [], [] ];
        return y ? [ ...y[1], { ...x, declarations: [ { ...d, init: y[0] } ] }, ...y[2] ] : [ { ...x, declarations: [ d ] } ];
      });
    }
    case 'ReturnStatement': { const y = x.argument && hasStep(x.argument) ? unstepped(x.argument) : null; return y && y[2].length === 0 ? [ ...y[1], { ...x, argument: y[0] } ] : [ x ]; }
    case 'ExpressionStatement': {
      const e = x.expression, as = y => ({ ...x, expression: y });
      if (e.type === 'SequenceExpression') return e.expressions.flatMap(y => apart(as(y)));
      if (e.type === 'LogicalExpression' && e.operator !== '??') {
        const yes = apart(as(e.right));
        return yes.length > 1 || yes[0].expression !== e.right ? [ { type: 'IfStatement', test: e.operator === '&&' ? e.left : { type: 'UnaryExpression', operator: '!', prefix: true, argument: e.left }, consequent: blockOf(yes), alternate: null } ] : [ x ];
      }
      if (e.type !== 'AssignmentExpression') return [ x ];
      // a = b = 0
      if (e.operator === '=' && e.right.type === 'AssignmentExpression' && e.right.operator === '=') {
        // (a target is read before what it is given)
        if (conflict(touchesOfTarget(e.left, '='), touches(e.right))) return [ x ];
        let last = e.right;
        while (last.type === 'AssignmentExpression' && last.operator === '=') last = last.right;
        const names = find([ e ], y => y.type === 'AssignmentExpression').map(y => isSteady(y.left) ? pathText(y.left) : null);
        if (last.type === 'Literal' || last.type === 'Identifier' && !names.includes(last.name) && !names.includes(null)) return [ ...apart(as(e.right)), ...apart(as({ ...e, right: last })) ];
        if (e.right.left.type === 'Identifier') return [ ...apart(as(e.right)), ...apart(as({ ...e, right: e.right.left })) ];
        return [ x ];
      }
      const y = hasStep(e) ? unstepped(e) : null;
      return y && y[1].length + y[2].length > 0 ? [ ...y[1], as(y[0]), ...y[2] ] : [ x ];
    }
    case 'SwitchStatement': return [ switched(x) ?? x ];
  }
  return [ x ];
};
// switch as ifs, where each case ends in a break, a return or a continue, or is empty
const switched = x => {
  if (x.discriminant.type !== 'Identifier' || x.cases.length > 12) return null;
  const hasBreak = y => find(y, z => z.type === 'BreakStatement' && !z.label).length > 0, groups = [];
  let tests = [];
  for (const [ i, { test, consequent } ] of x.cases.entries()) {
    if (test && !(test.type === 'Literal' && typeof test.value === 'number') || !test && i < x.cases.length - 1) return null;
    tests.push(test);
    if (consequent.length === 0 && i < x.cases.length - 1) continue;
    const list = consequent.length === 1 && consequent[0].type === 'BlockStatement' ? consequent[0].body : consequent, last = list.at(-1), ends = last?.type === 'BreakStatement' && !last.label;
    if (!ends && i < x.cases.length - 1 && !(last && runLeaves(last)) || hasBreak(ends ? list.slice(0, -1) : list)) return null;
    groups.push([ tests, ends ? list.slice(0, -1) : list ]);
    tests = [];
  }
  const is = test => ({ type: 'BinaryExpression', operator: '===', left: x.discriminant, right: test });
  return groups.reduceRight((rest, [ of, list ]) => of.includes(null) ? blockOf(list.flatMap(apart))
    : { type: 'IfStatement', test: of.map(is).reduce((left, right) => ({ type: 'LogicalExpression', operator: '||', left, right })), consequent: { type: 'BlockStatement', body: list.flatMap(apart) }, alternate: rest }, null);
};

// body from there on, or the whole of loop: { decl, type }, its init made already
const numberRun = (scope, body, from, loop = null) => {
  if (globalThis.precompile || process.env.PORF_NO_NUMBER_RUNS || Prefs.d || !Prefs.ic || scope.asUsual || scope.loopTypes || scope.inEval || scope.generator || scope.async || scope._feedbackPlan || runsOnce(scope)) return null;
  // places: what elements (at) or fields are taken from, a variable's or this (node), or a field (name) or an element
  // (key) of another place (of); vars: name -> { set: here, before: its value from before is used, bool: a boolean,
  // asked: only whether it is true, whatever it is, fresh: declared without a value, not set yet }; indexed: name -> where
  // it is read
  // here: where the analysis is on its way: unset: variables that may not have a value there, gone: those given a place,
  // whatever it is, which are not read from there on, moved: name -> what its value is worked out from, of those that no
  // longer have the one from the start, or null
  // held: functions that variables have (see taken.js); a place's methods: which function each name is
  // known: tests that the run's own guards decide
  // order: what has to be asked, in turn: a place ({ id }), an element ({ id, key }); keys: which one an element's node is
  // carried: all that are gone somewhere; asIs: tests of variables as they are
  const places = new Map(), vars = new Map(), indexed = new Map(), held = new Map(), known = new Map(), owner = thisOwner(scope)?._ownerClass ?? null;
  const order = [], keys = new Map(), carried = new Set(), asIs = new Set();
  let undo = [], uses = 0, here = { unset: new Set(), gone: new Set(), moved: new Map() };
  const put = (map, key, value) => { const had = map.get(key); undo.push(() => had === undefined ? map.delete(key) : map.set(key, had)); map.set(key, value); return true; };
  const add = (set, x) => { if (!set.has(x)) { undo.push(() => set.delete(x)); set.add(x); } return true; };
  const ask = step => { undo.push(() => order.pop()); order.push(step); return true; };
  const moveTo = (name, by) => { here = { ...here, moved: new Map(here.moved).set(name, by) }; return true; };
  const meet = (a, b) => {
    const moved = new Map();
    for (const [ name ] of [ ...a.moved, ...b.moved ]) moved.set(name, a.moved.get(name) === b.moved.get(name) ? a.moved.get(name) : null);
    return { unset: new Set([ ...a.unset, ...b.unset ]), gone: new Set([ ...a.gone, ...b.gone ]), moved };
  };
  const plain = x => x._resolvedVariable != null && !x._tdz && !x._withs;
  // a variable of this function that can be stored to here
  const isOwn = x => x._taken || plain(x) && !x._selfBinding && [ 'let', 'var', 'param' ].includes(x._resolvedVariable.kind) &&
    // the program's own and what a closure has are stored in the ordinary way
    x._resolvedVariable.scope.type !== 'Program' && !scope.closureOwnLocals?.[x.name] && !scope.closureCaptures?.[x.name];
  const read = x => {
    if (places.has(x.name) || here.unset.has(x.name) || carried.has(x.name)) return false;
    const had = vars.get(x.name);
    if (had && !had.asked) return !had.bool;
    if (constNumber(x) === null) {
      if (!plain(x)) return false;
      const t = getNodeType(scope, x);
      if (t != null && t !== TYPES.number) return false;
    }
    return put(vars, x.name, { node: x, type: getNodeType(scope, x), set: false, before: true });
  };
  const set = (x, maybe, declared, bool = false) => {
    if (x.type !== 'Identifier' || places.has(x.name) || carried.has(x.name) || !declared && !isOwn(x)) return false;
    if (!x._taken && declared && (x._resolvedVariable?.scope.type === 'Program' || scope.closureOwnLocals?.[x.name] || scope.closureCaptures?.[x.name])) return false;
    const v = vars.get(x.name), kind = scope.locals[x.name]?.type;
    // (a local of another type has no room for a boolean)
    if (!declared && kind !== undefined && kind !== T.jsval && (bool || kind !== T.f64 && kind !== T.i32 && kind !== T.i64)) return false;
    if (v && !v.fresh && !!v.bool !== bool && !(v.asked && bool)) return false;
    if (here.unset.has(x.name)) { here = { ...here, unset: new Set(here.unset) }; here.unset.delete(x.name); }
    moveTo(x.name, null);
    if (v?.set) return !v.fresh || put(vars, x.name, { ...v, fresh: false, bool });
    return put(vars, x.name, { node: x, type: getNodeType(scope, x), set: true, before: !declared && (maybe || !!v || indexed.has(x.name)), inner: declared && (loop !== null || maybe || !!x._taken), bool });
  };
  // let x; its value comes later
  const fresh = (x, maybe) => {
    if (places.has(x.name) || indexed.has(x.name) || carried.has(x.name) || vars.has(x.name) && !vars.get(x.name).inner) return false;
    here = { ...here, unset: new Set(here.unset).add(x.name) };
    moveTo(x.name, null);
    return vars.has(x.name) || put(vars, x.name, { node: x, set: true, before: false, inner: loop !== null || maybe || !!x._taken, fresh: true });
  };
  // whether a variable is true, all that is asked of it
  const asks = x => {
    if (places.has(x.name) || here.unset.has(x.name) || carried.has(x.name)) return false;
    if (vars.has(x.name)) return true;
    if (constNumber(x) !== null || getNodeType(scope, x) === TYPES.number) return read(x);
    return plain(x) && put(vars, x.name, { node: x, type: getNodeType(scope, x), set: false, before: true, asked: true });
  };
  // best = b, n = n.next: a variable is given a path, or null
  const carries = x => x.type === 'ConditionalExpression' ? carries(x.consequent) || carries(x.alternate) : x.type === 'ThisExpression' || x.type === 'Literal' && x.value === null && !x.regex && !x.bigint || x.type === 'Identifier' && places.has(x.name);
  const carry = (to, x) => x.type === 'ConditionalExpression' ? truth(x.test) && carry(to, x.consequent) && carry(to, x.alternate)
    : x.type === 'Literal' ? x.value === null : place(x) !== null;

  // ---- an index: worked out from what there is at the start, before the run sets or stores anything, so that it can be
  // asked about first. A variable that was set since stands for what that was worked out from; null: not known
  const literal = value => ({ type: 'Literal', value });
  const begin = (x, room = { left: 24 }) => {
    if (--room.left < 0) return null;
    switch (x.type) {
      case 'Literal': return x;
      // (an index in an index was worked out already)
      case 'Identifier': return !x._start && here.moved.has(x.name) ? here.moved.get(x.name) : { ...x, _start: true };
      case 'UnaryExpression': { const argument = begin(x.argument, room); return argument && { ...x, argument }; }
      case 'BinaryExpression': {
        const left = begin(x.left, room), right = left && begin(x.right, room), of = y => y.type === 'Literal' && typeof y.value === 'number' && Number.isInteger(y.value);
        if (!right) return null;
        if (x.operator === '+' || x.operator === '-') {
          if (of(left) && of(right)) return literal(x.operator === '+' ? left.value + right.value : left.value - right.value);
          // i + 1 + 1
          if (of(right) && left.type === 'BinaryExpression' && (left.operator === '+' || left.operator === '-') && of(left.right)) {
            const by = (left.operator === '+' ? left.right.value : -left.right.value) + (x.operator === '+' ? right.value : -right.value);
            return by === 0 ? left.left : { ...left, operator: by > 0 ? '+' : '-', right: literal(Math.abs(by)) };
          }
        }
        return { ...x, left, right };
      }
      case 'MemberExpression': { const property = x.computed ? begin(x.property, room) : x.property; return property && { ...x, property }; }
      case 'CallExpression': { const args = x.arguments.map(y => begin(y, room)); return args.every(y => y) ? { ...x, arguments: args } : null; }
    }
    return null;
  };
  // set, and what to from now on
  const setTo = (x, maybe, declared, to) => { const by = begin(to); return set(x, maybe, declared) && moveTo(x.name, by); };
  const isStored = name => [ ...places.values() ].some(p => name !== null ? ((p.fields?.get(name)?.how ?? 0) & (RUN_WRITE | RUN_FLAG)) !== 0 : !p.holds && [ ...p.at?.values() ?? [] ].some(a => (a.how & RUN_WRITE) !== 0));
  const firstOf = x => {
    if (x.computed ? isStored(null) : !isField(x) || isStored(x.property.name)) return null;
    if (x.computed) { const [ id, key ] = elementOf(x, RUN_READ); return id === null ? null : `${id}[${key}]`; }
    return member(x, RUN_READ) ? `${place(x.object)}.${x.property.name}` : null;
  };
  // its value at the start is a number
  const began = x => {
    const v = vars.get(x.name);
    return !v?.set ? read(x) : !v.bool && !v.asked && !v.inner && (v.before || put(vars, x.name, { ...v, before: true }));
  };
  // any number
  const first = x => {
    switch (x.type) {
      case 'Literal': return typeof x.value === 'number' ? String(x.value) : null;
      case 'Identifier': return runConstant(x) !== null || began(x) ? x.name : null;
      case 'UnaryExpression': { const y = x.operator === '-' || x.operator === '+' ? first(x.argument) : null; return y && `${x.operator}${y}`; }
      case 'BinaryExpression': { const l = NUMBER_OPERATORS.has(x.operator) && !RUN_COMPARE.has(x.operator) ? first(x.left) : null, r = l && first(x.right); return r && `(${l}${x.operator}${r})`; }
      case 'MemberExpression': return firstOf(x);
      case 'CallExpression': { const y = x.arguments.length === (RUN_MATH[runMath(x)] ?? RUN_LIBM[runMath(x)]) ? x.arguments.map(first) : [ null ]; return y.every(z => z) ? `${runMath(x)}(${y.join()})` : null; }
    }
    return null;
  };
  // a whole number
  const index = x => {
    switch (x.type) {
      case 'Identifier': {
        if (!plain(x) || places.has(x.name) || carried.has(x.name) || here.unset.has(x.name) || vars.has(x.name) && !vars.get(x.name).asked && !began(x)) return null;
        const t = getNodeType(scope, x);
        if (t != null && t !== TYPES.number) return null;
        if (!indexed.has(x.name)) put(indexed, x.name, x);
        return x.name;
      }
      case 'BinaryExpression': if ([ '+', '-', '*' ].includes(x.operator)) { const l = index(x.left), r = l && index(x.right); return r && `(${l}${x.operator}${r})`; } return x.operator === '/' || x.operator === '**' ? null : first(x);
      case 'CallExpression': return [ 'floor', 'ceil', 'trunc' ].includes(runMath(x)) ? first(x) : null;
      case 'Literal': case 'MemberExpression': return first(x);
    }
    return null;
  };
  // ---- places
  const isField = x => x.type === 'MemberExpression' && !x.computed && !x.optional && x.property.type === 'Identifier' && ctHash(x) !== null;
  const listOf = x => { const t = kindOfList(x, owner); return t != null && isRunList(t) ? t : null; };
  const place = x => {
    if (x.type === 'ThisExpression') {
      if (x._classThis || x._derivedThis || scope.overrideThis || scope.ast?._thisBinding) return null;
      return places.has('this') || put(places, 'this', { node: x }) && ask({ id: 'this' }) ? 'this' : null;
    }
    if (x.type === 'Identifier') {
      if (here.gone.has(x.name)) return null;
      if (places.has(x.name)) return x.name;
      if (!plain(x) || vars.has(x.name) || indexed.has(x.name)) return null;
      const t = getNodeType(scope, x);
      return (t == null || t === TYPES.object || isRunList(t)) && put(places, x.name, { node: x, known: t, list: t != null && isRunList(t) ? t : listOf(x) }) && ask({ id: x.name }) ? x.name : null;
    }
    const from = placeFrom(x);
    return from && (places.has(from.id) || put(places, from.id, from) && ask({ id: from.id })) ? from.id : null;
  };
  // a place that is an element or a field of one
  const placeFrom = x => {
    if (x.type === 'MemberExpression' && x.computed) {
      const [ of, key ] = elementOf(x, RUN_PLACE);
      return of === null ? null : { id: `${of}[${key}]`, of, key, list: listOf(x) };
    }
    if (!isField(x)) return null;
    const of = place(x.object), name = x.property.name;
    return of !== null && use(of, name, RUN_PLACE) ? { id: of + '.' + name, of, name, list: listOf(x) } : null;
  };
  // a field is a number, a place or a boolean, not two of them; a list has numbers or places
  const use = (id, name, how) => {
    const p = places.get(id), all = (p.fields?.get(name)?.how ?? 0) | how, is = [ RUN_READ | RUN_WRITE, RUN_PLACE, RUN_FLAG ].filter(x => (all & x) !== 0);
    if (p.at || p.known != null && p.known !== TYPES.object || is.length > 1 || p.fields?.size === 8 && !p.fields.has(name)) return false;
    uses++;
    return p.fields?.get(name)?.how === all || put(places, id, { ...p, fields: new Map(p.fields).set(name, { how: all, k: p.fields?.get(name)?.k ?? p.fields?.size ?? 0 }) });
  };
  const elementOf = (x, how) => {
    const none = [ null ], property = begin(x.property), whole = property?.type === 'Literal', holds = how === RUN_PLACE;
    if (x.optional || !property || whole && !(Number.isInteger(property.value) && property.value >= 0 && property.value < 65536)) return none;
    const key = index(property), id = key === null ? null : place(x.object), p = places.get(id);
    if (id === null || p.fields || p.known === TYPES.object || holds && p.known != null && p.known !== TYPES.array || p.at?.size > 0 && !!p.holds !== holds) return none;
    if ((how & RUN_WRITE) !== 0 && (p.known ?? p.list) === TYPES.uint8clampedarray) return none;
    uses++;
    const had = p.at?.get(key), all = (had?.how ?? 0) | how;
    if (had?.how !== all) put(places, id, { ...p, holds, at: new Map(p.at).set(key, { node: property, whole, how: all }) });
    if (!had) ask({ id, key });
    keys.set(x, key);
    return [ id, key ];
  };
  const member = (x, how) => {
    if (x.computed) return elementOf(x, how)[0] !== null;
    if (!isField(x)) return false;
    const id = place(x.object), p = places.get(id);
    if (id === null) return false;
    if (x.property.name === 'length' && how === RUN_READ && !p.fields && (p.at || p.known != null && isRunList(p.known) || p.list !== null || loop?.lists.has(pathText(x.object)))) return put(places, id, { ...p, at: p.at ?? new Map() });
    // a constructor adds them
    if ((how === RUN_WRITE || how === RUN_FLAG) && scope.constr && id === 'this') return false;
    return use(id, x.property.name, how);
  };
  // ---- tests
  // z === undefined, where z is a number here (or in what follows from it, z = this.z, would be)
  const isValue = (x, then) => {
    if (x.type === 'Literal') return typeof x.value === 'number';
    if (x.type !== 'Identifier' || places.has(x.name) || here.unset.has(x.name)) return false;
    if (vars.has(x.name)) return !vars.get(x.name).asked;
    return then.some(y => find(y, z => z.type === 'AssignmentExpression' && z.operator === '=' && z.left.type === 'Identifier' && z.left.name === x.name && NUMBERLIKE.has(z.right.type)).length > 0) && read(x);
  };
  const decided = (x, then = []) => {
    if (x.type === 'UnaryExpression' && x.operator === '!') { const d = decided(x.argument, then); return d === null ? null : !d; }
    if (x.type === 'LogicalExpression' && x.operator !== '??') {
      const l = decided(x.left, then), r = l === null || l === (x.operator === '||') ? l : decided(x.right, then);
      return r;
    }
    if (x.type !== 'BinaryExpression' || !RUN_EQUAL.has(x.operator)) return null;
    const of = isNothing(x.right) ? x.left : isNothing(x.left) ? x.right : null;
    return of && isValue(of, then) ? x.operator[0] === '!' : null;
  };
  const decide = (x, then) => { const d = decided(x, then); if (d !== null) known.set(x, d); return d; };
  // whether a test may be one of what there is, a flag or what kind something is, not of how large a number is
  const ofKind = x => x.type === 'LogicalExpression' ? ofKind(x.left) || ofKind(x.right) : x.type === 'UnaryExpression' ? ofKind(x.argument) : x.type !== 'BinaryExpression' || RUN_EQUAL.has(x.operator);
  // what is behind such a test is asked for before it: an object first reached there may well be missing where it fails
  const behind = (test, f) => {
    const had = places.size, r = f();
    if (!r || places.size === had || !ofKind(test)) return r;
    // (one that has another name already was there before)
    const all = [ ...places.values() ], before = all.slice(0, had);
    return all.slice(had).every(p => !p.of || before.some(q => q.of === p.of && q.name === p.name && q.key === p.key));
  };
  // n, n !== null: of a variable that has objects, or of a field, whatever it has. (Not of const o = list[i]: that
  // variable is only set once the turn is through)
  const isThere = x => {
    if (x.type === 'UnaryExpression' && x.operator === '!') return isThere(x.argument);
    const y = x.type === 'BinaryExpression' && RUN_EQUAL.has(x.operator) ? isNothing(x.right) ? x.left : isNothing(x.left) ? x.right : null : x.type === 'Identifier' ? x : null;
    if (y?.type === 'MemberExpression') return !y.computed && y.property.name !== 'length' && member(y, RUN_TRUTH);
    return y?.type === 'Identifier' && !here.gone.has(y.name) && !vars.has(y.name) && plain(y) && (places.has(y.name) ? !places.get(y.name).of : !!loop?.objects.has(y.name)) && add(asIs, x);
  };
  const number = x => {
    switch (x?.type) {
      case 'Literal': return typeof x.value === 'number';
      case 'Identifier': return runConstant(x) !== null || read(x);
      case 'MemberExpression': return member(x, RUN_READ);
      case 'UnaryExpression': return (x.operator === '-' || x.operator === '+' || x.operator === '~') && number(x.argument);
      case 'BinaryExpression': return NUMBER_OPERATORS.has(x.operator) && !RUN_COMPARE.has(x.operator) && number(x.left) && number(x.right);
      case 'ConditionalExpression': { const d = decide(x.test); return d !== null ? number(d ? x.consequent : x.alternate) : truth(x.test) && behind(x.test, () => number(x.consequent) && number(x.alternate)); }
      case 'LogicalExpression': return x.operator !== '??' && number(x.left) && number(x.right);
      case 'CallExpression': return (x.arguments.length === (RUN_MATH[runMath(x)] ?? RUN_LIBM[runMath(x)]) || RUN_MANY.has(runMath(x)) && x.arguments.length > 2) && x.arguments.every(number);
    }
    return false;
  };
  const truth = x => decide(x) !== null || isThere(x) ? true : x.type === 'BinaryExpression' ? RUN_COMPARE.has(x.operator) ? number(x.left) && number(x.right) : number(x)
    : x.type === 'LogicalExpression' ? x.operator !== '??' && truth(x.left) && behind(x.left, () => truth(x.right))
    : x.type === 'Identifier' ? asks(x)
    : x.type === 'Literal' ? typeof x.value === 'boolean'
    : x.type === 'MemberExpression' ? x.computed || x.property.name === 'length' ? number(x) : member(x, RUN_TRUTH)
    : x.type === 'UnaryExpression' && x.operator === '!' ? truth(x.argument) : number(x);
  // its value is a boolean, if self's is (which is then tested)
  const isTruth = (x, self = null) => x.type === 'BinaryExpression' ? RUN_COMPARE.has(x.operator) : x.type === 'UnaryExpression' ? x.operator === '!'
    : x.type === 'LogicalExpression' ? x.operator !== '??' && isTruth(x.left, self) && isTruth(x.right, self)
    : x.type === 'Literal' ? typeof x.value === 'boolean'
    : x.type === 'Identifier' && (vars.has(x.name) ? !!vars.get(x.name).bool || vars.get(x.name).asked && x.name === self : plain(x) && (getNodeType(scope, x) ?? (x.name === self ? TYPES.boolean : null)) === TYPES.boolean);
  // ---- statements
  // const e = m.elements or const b = bodies[i], where elements or fields of it come later
  const isPlace = (name, list, at) => !vars.has(name) && !indexed.has(name) && !places.has(name) && !carried.has(name) &&
    list.slice(at).some(x => find(taken(scope, x, owner), y => y.type === 'MemberExpression' && y.object.type === 'Identifier' && y.object.name === name).length > 0);
  const names = (d, maybe, list, at) => {
    if (d.init.type !== 'MemberExpression' || !isPlace(d.id.name, list, at)) return false;
    const from = placeFrom(d.init);
    return from !== null && put(places, d.id.name, { ...from, named: true, inner: loop !== null || maybe || !!d.id._taken }) && ask({ id: d.id.name });
  };
  // const { x, y } = v
  const takes = (d, kind, maybe, list, at) => {
    const of = [ 'Identifier', 'ThisExpression', 'MemberExpression' ].includes(d.init.type) ? place(d.init) : null;
    return of !== null && d.id.properties.length > 0 && d.id.properties.every(({ type, computed, key, value }) => {
      if (type !== 'Property' || computed || key.type !== 'Identifier' || value.type !== 'Identifier' || ctHash({ property: key }) === null) return false;
      return kind === 'const' && isPlace(value.name, list, at) ? use(of, key.name, RUN_PLACE) && put(places, value.name, { of, name: key.name, named: true, inner: loop !== null || maybe || !!value._taken, list: listOf(value) }) && ask({ id: value.name })
        : use(of, key.name, RUN_READ) && set(value, maybe, kind !== 'var');
    });
  };
  const declares = (x, maybe, list, at) => x.declarations.every(d => !d.id.typeAnnotation && (!d.init ? x.kind === 'let' && d.id.type === 'Identifier' && fresh(d.id, maybe) : d.id.type === 'ObjectPattern' ? takes(d, x.kind, maybe, list, at)
    : d.id.type === 'Identifier' && (x.kind === 'const' && names(d, maybe, list, at) ||
      (isTruth(d.init) ? truth(d.init) && set(d.id, maybe, x.kind !== 'var', true) : number(d.init) && setTo(d.id, maybe, x.kind !== 'var', d.init)))));
  // one of two ways, or one that may be skipped: what may have no value after either has none for sure
  const either = (yes, no, yesLeaves = false, noLeaves = false) => {
    const before = here;
    if (!yes()) return false;
    const after = here;
    here = before;
    if (no && !no()) return false;
    if (noLeaves) here = after;
      else if (!yesLeaves) here = meet(here, after);
    return true;
  };
  // where each continue is
  const nexts = [];
  const effect = (e, maybe) => {
    switch (e.type) {
      case 'SequenceExpression': return e.expressions.every(x => effect(x, maybe));
      case 'LogicalExpression': return e.operator !== '??' && truth(e.left) && behind(e.left, () => either(() => effect(e.right, true), null));
      case 'ConditionalExpression': { const d = decide(e.test, [ e.consequent, e.alternate ]); if (d !== null) return effect(d ? e.consequent : e.alternate, maybe); } return truth(e.test) && behind(e.test, () => either(() => effect(e.consequent, true), () => effect(e.alternate, true)));
      case 'UpdateExpression': return e.argument.type === 'Identifier' ? read(e.argument) && setTo(e.argument, maybe, false, { type: 'BinaryExpression', operator: e.operator[0], left: e.argument, right: literal(1) }) : e.argument.type === 'MemberExpression' && member(e.argument, RUN_READ | RUN_WRITE);
      case 'AssignmentExpression': {
        const both = e.operator !== '=', { left, right } = e;
        if (both && (!NUMBER_OPERATORS.has(e.operator.slice(0, -1)) || e.operator === '**=')) return false;
        if (!both && left.type === 'Identifier' && !vars.has(left.name) && (places.has(left.name) || loop?.objects.has(left.name) || carries(right)))
          return isOwn(left) && !indexed.has(left.name) && !places.get(left.name)?.of && carry(left, right) && add(carried, left.name) && (here = { ...here, gone: new Set(here.gone).add(left.name) }, true);
        if (!both && isTruth(right, left.type === 'Identifier' && right.type === 'LogicalExpression' ? left.name : null)) return truth(right) && (left.type === 'Identifier' ? set(left, maybe, false, true) : isField(left) && member(left, RUN_FLAG));
        if (left.type === 'Identifier') return (!both || read(left)) && number(right) && setTo(left, maybe, false, both ? { type: 'BinaryExpression', operator: e.operator.slice(0, -1), left, right } : right);
        // (what is read before it is stored is known first)
        return left.type === 'MemberExpression' && number(right) && member(left, both ? RUN_READ | RUN_WRITE : RUN_WRITE);
      }
    }
    return false;
  };
  // returns a number, a boolean, null, or a place's variable or this as it is
  const back = x => x.type === 'SequenceExpression' ? x.expressions.slice(0, -1).every(y => effect(y, false)) && back(x.expressions.at(-1))
    : x.type === 'Literal' && typeof x.value !== 'number' && typeof x.value !== 'boolean' ? !x.regex && !x.bigint && !scope.constr
    : x.type === 'ThisExpression' || x.type === 'Identifier' && places.has(x.name) && !places.get(x.name).of ? !scope.constr && place(x) !== null : isTruth(x) ? !scope.constr && truth(x) : number(x);
  const statement = (x, maybe, list = [], at = 0) => {
    switch (x.type) {
      case 'VariableDeclaration': return x.kind !== 'using' && declares(x, maybe, list, at);
      case 'BlockStatement': return x.body.every((y, i) => statement(y, maybe, x.body, i));
      case 'EmptyStatement': return true;
      case 'IfStatement': { const d = decide(x.test, [ x.consequent, x.alternate ?? [] ]); if (d !== null) return d ? statement(x.consequent, maybe) : !x.alternate || statement(x.alternate, maybe); } return truth(x.test) && behind(x.test, () => either(() => statement(x.consequent, true), x.alternate ? () => statement(x.alternate, true) : null, runLeaves(x.consequent), !!x.alternate && runLeaves(x.alternate)));
      case 'ContinueStatement': nexts.push(here); // falls through
      case 'BreakStatement': return maybe && !(loop && x.label);
      case 'ReturnStatement': return x.argument ? back(x.argument) : maybe && !scope.constr;
      case 'ExpressionStatement': return effect(x.expression, maybe);
      case 'TakenHeld': return held.has(x.callee.name) || put(held, x.callee.name, x.callee);
      case 'TakenMethod': {
        const id = place(x.object), p = places.get(id);
        if (id === null || p.at || p.known != null && p.known !== TYPES.object || ctHash({ property: { name: x.name } }) === null || p.methods?.size === 8 || (p.methods?.get(x.name) ?? x._func) !== x._func) return false;
        uses++;
        return put(places, id, { ...p, fields: p.fields ?? new Map(), methods: new Map(p.methods).set(x.name, x._func) });
      }
    }
    return false;
  };
  let n = 0, returns = false, tests = [];
  // (written with the calls it takes in, see taken.js)
  const written = [];
  if (loop) {
    let { test, update } = loop.decl, inside = taken(scope, loop.decl.body, owner).flatMap(apart);
    if (update) update = apart({ type: 'ExpressionStatement', expression: update });
    // while (i--): the test is part of the turn
    if (test && hasStep(test) && loop.type !== 'dowhile') {
      const y = unstepped(test);
      if (!y) return null;
      inside = [ ...y[1], { type: 'IfStatement', test: { type: 'UnaryExpression', operator: '!', prefix: true, argument: y[0] }, consequent: { type: 'BlockStatement', body: [ ...y[2], { type: 'BreakStatement', label: null } ] }, alternate: null }, ...y[2], ...inside ];
      test = null;
    }
    loop.update = update ?? [];
    loop.objects = new Set(find([ test, update, inside ], y => y.type === 'MemberExpression' && y.object.type === 'Identifier').map(y => y.object.name));
    loop.lists = new Set(find([ test, update, inside ], y => y.type === 'MemberExpression' && y.computed).map(y => pathText(y.object)));
    tests = test ? conjuncts(test) : [];
    const turn = () => inside.every((y, i) => statement(y, false, inside, i));
    if (!(loop.type === 'dowhile' ? turn() && tests.every(truth) : tests.every(truth) && turn() && (here = nexts.reduce(meet, here), loop.update.every(x => statement(x, false))))) return null;
    written.push(...inside);
  } else {
    const steps = [], back1 = () => { const last = steps.pop(); while (last.undo.length > 0) last.undo.pop()(); ({ n, uses, here } = last); written.length = last.written; };
    while (from + n < body.length && uses < 200) {
      const x = body[from + n];
      if (isEmptyNode(x)) { n++; continue; }
      steps.push({ undo: undo = [], n, uses, here, written: written.length });
      const list = taken(scope, x, owner).flatMap(apart), after = list.length === 1 && list[0] === x ? null : [ ...list, ...body.slice(from + n + 1) ];
      if (!list.every((y, i) => after ? statement(y, false, after, i) : statement(y, false, body, from + n))) { back1(); break; }
      written.push(...list);
      n++;
      if (x.type === 'ReturnStatement') { returns = true; break; }
    }
    // one declared in the run and used after it has a value by then
    while (!returns && steps.length > 0 && [ ...here.unset ].some(x => !vars.get(x).inner)) back1();
  }
  // a list or an object that a place is but nothing is taken from: what it is was never asked
  // (one that is only given to what follows, const pivot = this.pivot, may be anything, unless what it is taken from is
  // stored to here)
  for (const p of places.values()) if (!p.fields && !p.holds && !p.at && !p.key && !(p.name && isStored(p.name))) p.loose = true;
  const lists = [ ...places.values() ].filter(p => !p.fields && !p.holds && !p.loose), unknown = lists.filter(p => (p.known ?? p.list) == null);
  const kinds = unknown.length === 0 ? [ null ] : RUN_LISTS.filter(t => t === TYPES.array || (t === TYPES.float32array ? namesFloat32 : namesFloat64));
  if (lists.some(p => !p.at) || !loop && uses - [ ...places.values() ].filter(p => p.loose).length < 3) return { n, places: null };
  return { n, places, vars, indexed, order, keys, kinds, returns, written, held, known, asIs, carried, loop, tests };
};

// what a run asks of an object: its shape, then up to two words of its values' types, learnt from an object that came by
// (see __Porffor_object_fieldsLearn, which has the layout). objects: the fields that must hold one
const runEntry = (scope, fields, objects) => {
  const bytes = new Array(48).fill(0);
  bytes.fill(0xff, 0, 4);
  bytes[44] = fields.size;
  bytes[45] = fields.size > 4 ? 2 : 1;
  for (const [ name, { how } ] of fields) {
    const hash = ctHash({ property: { name } });
    bytes.push(hash & 0xff, (hash >> 8) & 0xff, (hash >> 16) & 0xff, (hash >> 24) & 0xff, 0, 0, 0, 0,
      (how & RUN_PLACE) !== 0 ? objects.has(name) ? TYPES.object : 0 : (how & RUN_FLAG) !== 0 ? TYPES.boolean : (how & (RUN_READ | RUN_WRITE)) !== 0 ? TYPES.number : 0,
      (how & (RUN_WRITE | RUN_FLAG)) !== 0 ? 1 : 0, 0, 0);
  }
  return DataRef(dataSeg(unitOf(scope), null, bytes));
};

// what a run asks of an object whose methods it has taken in: its shape, which fixes its prototype, that one's shape,
// and where on the prototype each method is (see __Porffor_object_methodsLearn)
const runMethods = (scope, methods) => {
  const bytes = new Array(20).fill(0);
  bytes.fill(0xff, 0, 4);
  bytes[16] = methods.size;
  for (const name of methods.keys()) {
    const hash = ctHash({ property: { name } });
    bytes.push(hash & 0xff, (hash >> 8) & 0xff, (hash >> 16) & 0xff, (hash >> 24) & 0xff, 0, 0, 0, 0);
  }
  return DataRef(dataSeg(unitOf(scope), null, bytes));
};

const genNumberRun = (scope, statements, plan) => {
  const { places, vars, indexed, order, keys, kinds, returns, written, held, known, asIs, carried, loop, tests } = plan;
  let asUsual;
  scope.asUsual = true;
  try { asUsual = collect(scope, loop ? () => genLoop(scope, loop.decl, loop.type) : () => { for (const x of statements) if (!isEmptyNode(x)) { wayMark(scope, x); genStmt(scope, x); } }); } finally { scope.asUsual = false; }
  const give = () => { for (const x of asUsual) stmt(scope, x); }, from = curBlock(scope).length;
  // set here: a local that holds any value or a number, and that no closure has
  const ours = name => { const l = scope.locals[name]; return l && !scope.closureOwnLocals?.[name] && !scope.closureCaptures?.[name] ? l.type : null; };
  const isNumeric = t => t === T.f64 || t === T.i32 || t === T.i64;
  for (const [ name, v ] of vars) if (v.set && !v.inner && ours(name) !== T.jsval && (v.bool || !isNumeric(ours(name)))) return give();
  for (const [ name, p ] of places) if (p.named && !p.inner && ours(name) !== T.jsval) return give();
  for (const name of carried) if (ours(name) !== T.jsval) return give();
  const all = xs => xs.length === 0 ? Const(T.i32, 1) : xs.reduce((a, b) => Bin('&&', T.i32, a, b));
  const u32 = x => Const(T.u32, x);

  // ---- variables. One that holds nothing but numbers anyway is its own shadow
  const numericLocal = name => { const v = vars.get(name), t = !v || v.inner || v.bool ? null : ours(name); return isNumeric(t) ? t : null; };
  const rawLocal = name => { const { type, metadata } = scope.locals[name]; return type === T.i64 && metadata?.storageBits ? BoundedLocal(name, metadata.storageBits) : Local(name, type); };
  const shadow = name => vars.get(name)?.bool ? local(scope, '#b_' + name, T.i32) : numericLocal(name) !== null ? rawLocal(name) : local(scope, '#r_' + name, T.f64);
  const values = new Map(), ints = new Map(), found = new Map();
  // a variable of the module is read once
  const once = x => nKind(x) === K.Global ? tmp(scope, nType(x), x) : reuse(scope, x);
  // (that it has its value yet is one more test)
  const early = (node, asks) => {
    if (!node._tdzCheck) return node;
    asks.push(Bin('!=', T.i32, tdzFlag(scope, node.name), Const(T.i32, 0)));
    return { ...node, _tdzCheck: false };
  };
  // (a closure's variable comes with a type that is only known then)
  const isNumber = x => isRawNum(x) || nKind(x) === K.Const || nKind(x) === K.Box && nKind(x[N_B]) === K.Const && x[N_B][N_A] === TYPES.number;
  const valueOf = (node, asks) => {
    const x = generate(scope, early(node, asks));
    if (isNumber(x)) return once(numValue(x));
    const kept = once(x);
    asks.push(JvIsNum(kept));
    return JvNum(kept);
  };
  // whether it is true, of a boolean (tested to be one if it is set here) or of anything
  const truthOf = (v, asks) => {
    const { type } = v, x = generate(scope, early(v.node, asks));
    if (isRawNum(x) || type === TYPES.boolean) return tmp(scope, T.i32, truthy(scope, x, type));
    const kept = once(x);
    if (v.bool) asks.push(Bin('==', T.i32, JvType(kept), Const(T.i32, TYPES.boolean)));
    return tmp(scope, T.i32, truthy(scope, kept, v.bool ? TYPES.boolean : type));
  };

  // ---- what differs from turn to turn
  const setName = name => !!vars.get(name)?.set || carried.has(name);
  const hasStores = [ ...places.values() ].some(p => [ ...p.fields?.values() ?? [], ...p.holds ? [] : p.at?.values() ?? [] ].some(f => (f.how & (RUN_WRITE | RUN_FLAG)) !== 0));
  const nodeVaries = x => x.type === 'Identifier' ? setName(x.name) : x.type === 'MemberExpression' ? hasStores || placeVaries(placeId(x.object)) || x.computed && nodeVaries(x.property)
    : x.type === 'CallExpression' ? x.arguments.some(nodeVaries) : [ x.left, x.right, x.argument ].some(y => y && nodeVaries(y));
  const placeVaries = id => { const p = places.get(id); return p.of ? placeVaries(p.of) || p.key != null && nodeVaries(places.get(p.of).at.get(p.key).node) : carried.has(id); };
  const stepVaries = ({ id, key }) => loop !== null && (placeVaries(id) || key !== undefined && nodeVaries(places.get(id).at.get(key).node));

  const placeId = x => x.type === 'ThisExpression' ? 'this' : x.type === 'Identifier' ? x.name : placeId(x.object) + (x.computed ? `[${keys.get(x)}]` : '.' + x.property.name);
  const done = tmp(scope, T.i32, Const(T.i32, 0)), again = loop ? tmp(scope, T.i32) : null;

  // ---- places: { o: its value, ptr, entry and base of an object, base of a list, at: where its elements are }
  let shared = null;
  const kindOf = p => p.holds ? TYPES.array : p.known ?? p.list ?? shared;
  const fieldAt = (id, name, of = 4) => { const { entry, base } = found.get(id); return Bin('+', T.u32, base, Load('u16', entry, 48 + places.get(id).fields.get(name).k * 12 + of)); };
  // an object that is a field was tested with its object's other fields
  const settle = id => {
    const p = places.get(id), from = found.get(p.of), f = { at: new Map() };
    found.set(id, f);
    if (!p.of) {
      // (one that is given another each turn: whatever was known of the first)
      f.o = carried.has(id) ? rawLocal(id) : once(coerceValue(generate(scope, { ...p.node, _tdzCheck: false }), T.jsval));
      if (p.fields) f.ptr = reuse(scope, Select(Bin('==', T.i32, JvType(f.o), Const(T.i32, TYPES.object)), JvPtr(f.o), u32(0)));
    } else if (p.fields) {
      f.ptr = tmp(scope, T.u32, p.name ? JvPtr(Box(Load('f64', fieldAt(p.of, p.name), 0), Const(T.i32, TYPES.object))) : Call('porf_object_at', [ from.base, from.at.get(p.key).i ], T.u32));
      f.o = Box(Convert(T.f64, f.ptr, 0), Const(T.i32, TYPES.object));
    } else f.o = tmp(scope, T.jsval, p.name ? Box(Load('f64', fieldAt(p.of, p.name), 0), Load('u8', fieldAt(p.of, p.name, 6), 0)) : Call('porf_place_at', [ from.base, from.at.get(p.key).i ]));
    return f;
  };
  // learnt again at the first miss, the second, the fourth, the eighth: the shape most often there stays longest
  const learn = (entry, misses, by, o) => {
    const missed = tmp(scope, T.u32, Bin('+', T.u32, Load('u32', entry, misses), u32(1)));
    stmt(scope, Store('u32', entry, misses, missed));
    emitIf(scope, Bin('==', T.u32, Bin('&', T.u32, missed, Bin('-', T.u32, missed, u32(1))), u32(0)), () => {
      exprStmt(scope, builtinCall(scope, by, [ o, entry ]));
      if (loop) assign(scope, again, Const(T.i32, 1));
    });
  };
  const askObject = (id, then) => {
    const { fields, methods } = places.get(id), at = settle(id);
    const within = new Set([ ...places.values() ].filter(p => p.of === id && p.fields).map(p => p.name)), entry = at.entry = runEntry(scope, fields, within);
    emitIf(scope, Bin('==', T.u32, Load('u32', entry, 0), Load('u16', at.ptr, 6)), () => {
      at.base = tmp(scope, T.u32, Load('u32', at.ptr, 12));
      const word = k => {
        const types = Load('i64', Bin('+', T.u32, at.base, Load('u16', entry, 4 + k * 2)), 0), mask = Load('i64', entry, 8 + k * 16);
        return within.size > 0 || [ ...fields.values() ].some(f => (f.how & RUN_FLAG) !== 0) ? Call('porf_types_are', [ types, mask, Load('i64', entry, 16 + k * 16) ], T.i32) : Call('porf_types_numbers', [ types, mask ], T.i32);
      };
      const go = () => fields.size === 0 ? then() : emitIf(scope, fields.size > 4 ? Bin('&&', T.i32, word(0), word(1)) : word(0), then);
      if (!methods) return go();
      const m = runMethods(scope, methods), holder = tmp(scope, T.u32, Load('u32', m, 4));
      for (const func of methods.values()) func.referenced = true;
      emitIf(scope, all([ Bin('==', T.u32, Load('u32', m, 0), Load('u16', at.ptr, 6)), Bin('==', T.u32, Load('u32', m, 8), Load('u16', holder, 6)) ]), () => {
        const slots = tmp(scope, T.u32, Load('u32', holder, 12)), where = (i, of) => Bin('+', T.u32, slots, Load('u16', m, 20 + i * 8 + of));
        emitIf(scope, all([ ...methods.values() ].flatMap((func, i) => [
          Bin('==', T.i32, Load('u8', where(i, 6), 0), Const(T.i32, TYPES.function)),
          Bin('==', T.u32, Load('u32', JvPtr(Box(Load('f64', where(i, 4), 0), Const(T.i32, TYPES.function))), 0), FuncIdx(func.index))
        ])), go);
      }, () => learn(m, 12, '__Porffor_object_methodsLearn', at.o));
    }, () => learn(entry, 40, '__Porffor_object_fieldsLearn', at.o));
  };

  // ---- numbers from what there is before anything is set or stored: [ a u64, how large it can be ], or null
  const wholeOf = d => { const int = exactInt(d, true); return int && [ Convert(T.u64, reuse(scope, int[0]), 0), 2 ** int[1] ]; };
  // of one that may have a fraction: asked to have none
  const whole = (d, asks) => {
    const int = wholeOf(d);
    if (int) return int;
    const v = reuse(scope, d), i = tmp(scope, T.i32, Convert(T.i32, v, CONVERT_SIGNED));
    asks.push(Bin('==', T.f64, v, Convert(T.f64, i, CONVERT_SIGNED)));
    return [ Convert(T.u64, Convert(T.i64, i, CONVERT_SIGNED), 0), 2 ** 31 ];
  };
  const startOf = x => {
    switch (x.type) {
      case 'Literal': return Const(T.f64, x.value);
      case 'Identifier': return runConstant(x) !== null ? Const(T.f64, runConstant(x)) : loop && setName(x.name) ? numValue(shadow(x.name)) : values.get(x.name) ?? Convert(T.f64, Convert(T.i64, ints.get(x.name)[0], 0), CONVERT_SIGNED);
      case 'UnaryExpression': return x.operator === '-' ? Un('neg', T.f64, startOf(x.argument)) : startOf(x.argument);
      case 'BinaryExpression': return arithmetic(x.operator, startOf(x.left), startOf(x.right));
      case 'MemberExpression': {
        const id = placeId(x.object);
        // (one asked before the loop may have been stored to since)
        if (x.computed) return loop && hasStores && !stepVaries({ id, key: keys.get(x) }) ? elementLoad(id, keys.get(x)) : found.get(id).at.get(keys.get(x)).first;
        return places.get(id).fields ? Load('f64', fieldAt(id, x.property.name), 0) : lengthOf(id);
      }
      case 'CallExpression': return mathOf(x, x.arguments.map(startOf));
    }
  };
  const indexOf = (x, asks) => {
    if (x.type === 'Identifier') return ints.get(x.name);
    if (x.type === 'BinaryExpression' && [ '+', '-', '*' ].includes(x.operator)) {
      const l = indexOf(x.left, asks), r = l && indexOf(x.right, asks), most = r && (x.operator === '*' ? l[1] * r[1] : l[1] + r[1]);
      if (r && most < 2 ** 63.9) return [ Bin(x.operator, T.u64, l[0], r[0]), most ];
      // too large to tell from a small one
      return null;
    }
    return whole(startOf(x), asks);
  };
  const lengthOf = id => Convert(T.f64, Convert(T.u32, LenGet(JvPtr(found.get(id).o)), 0), 0);
  const elementReads = x => x.type === 'MemberExpression' && x.computed ? [ `${placeId(x.object)}[${keys.get(x)}]`, ...elementReads(x.property) ] : x.type === 'CallExpression' ? x.arguments.flatMap(elementReads) : [ x.left, x.right, x.argument ].flatMap(y => y ? elementReads(y) : []);

  // ---- lists
  const ctypeOf = kind => typedArrayElements[kind];
  const isWritten = a => (a.how & RUN_WRITE) !== 0;
  const address = (kind, base, { fixed, i }) => fixed !== null ? [ base, 4 + fixed * ctypeOf(kind)[1] ] : [ Bin('+', T.u64, Convert(T.u64, base, 0), Bin('*', T.u64, Convert(T.u64, i, 0), Const(T.u64, ctypeOf(kind)[1]))), 4 ];
  const elementLoad = (id, key) => {
    const p = places.get(id), f = found.get(id), a = f.at.get(key), kind = kindOf(p);
    if (kind === TYPES.array) return Call('porf_num_at', [ f.base, a.i ], T.f64);
    const v = Load(viewed(ctypeOf(kind)[0]), ...address(kind, f.base, a));
    return kind === TYPES.uint32array ? Convert(T.u32, v, 0) : v;
  };
  const askLists = (ids, then) => {
    const asks = [];
    for (const id of ids) {
      const p = places.get(id), kind = kindOf(p), { o } = settle(id);
      if (kind !== TYPES.array) typeUsed(scope, kind);
      asks.push(Bin('==', T.i32, JvType(o), Const(T.i32, kind)));
      // -1 where it has to be worked out
      if (kind !== TYPES.array) asks.push(Bin('>', T.i32, LenGet(JvPtr(o)), Const(T.i32, -1)));
    }
    emitIf(scope, all(asks), () => {
      for (const id of ids) if (places.get(id).at?.size > 0) found.get(id).base = tmp(scope, T.u32, Load('u32', JvPtr(found.get(id).o), 4));
      then();
    });
  };
  const holding = [ ...places.values() ].some(p => p.holds);
  const askElements = (some, then) => {
    const asks = [], bounds = [], most = new Map(), writing = new Set();
    for (const { id, key } of some) {
      const p = places.get(id), a = p.at.get(key), f = found.get(id);
      let i, x = null;
      if (a.whole) i = Const(T.i64, a.node.value);
        else {
          x = (indexOf(a.node, asks) ?? whole(startOf(a.node), asks))[0];
          x = reuse(scope, x);
          i = Convert(T.i64, x, 0);
        }
      f.at.set(key, { i, fixed: a.whole ? a.node.value : null });
      const isArray = kindOf(p) === TYPES.array, len = LenGet(JvPtr(f.o)), room = Load('i32', JvPtr(f.o), 8);
      if (a.whole) most.set(id, Math.max(most.get(id) ?? -1, a.node.value));
        else for (const n of isArray ? [ len, room ] : [ len ]) bounds.push(Bin('<', T.u64, x, Convert(T.u64, Convert(T.u32, n, 0), 0)));
      if (isArray && isWritten(a)) writing.add(id);
    }
    for (const [ id, k ] of most) for (const n of kindOf(places.get(id)) === TYPES.array ? [ LenGet(JvPtr(found.get(id).o)), Load('i32', JvPtr(found.get(id).o), 8) ] : [ LenGet(JvPtr(found.get(id).o)) ]) asks.push(Bin('>', T.u32, Convert(T.u32, n, 0), u32(k)));
    // its room has its top bit where stores ask first
    for (const id of writing) asks.push(Bin('>=', T.i32, Load('i32', JvPtr(found.get(id).o), 8), Const(T.i32, 0)));
    emitIf(scope, all([ ...asks, ...bounds ]), () => {
      const elements = [];
      for (const { id, key } of some) {
        const p = places.get(id), a = p.at.get(key), f = found.get(id);
        if (p.holds) continue;
        // one stored may be an object read here
        if (kindOf(p) === TYPES.array ? (a.how & RUN_READ) !== 0 || holding : needed.has(`${id}[${key}]`)) {
          const l = keep(id, key, false, elementLoad(id, key));
          f.at.get(key).first = l;
          if (kindOf(p) === TYPES.array) elements.push(l);
        }
      }
      if (elements.length === 0) return then();
      // in pairs, and pairs of those
      while (elements.length > 1) elements.push(Call('porf_num_both', elements.splice(0, 2), T.f64));
      emitIf(scope, Call('porf_num_ok', elements, T.i32), then);
    });
  };
  // elements another's index is worked out from
  const needed = new Set([ ...places.values() ].flatMap(p => [ ...p.at?.values() ?? [] ].flatMap(a => elementReads(a.node))));

  // asks for these in turn, and then does the rest where all of it is so
  const asked = (steps, then, k = 0) => {
    if (k === steps.length) return then();
    const { id, key } = steps[k], p = places.get(id);
    if (key !== undefined) {
      const some = [ steps[k++] ];
      while (k < steps.length && steps[k].key !== undefined && !elementReads(places.get(steps[k].id).at.get(steps[k].key).node).some(x => some.some(s => `${s.id}[${s.key}]` === x))) some.push(steps[k++]);
      return askElements(some, () => asked(steps, then, k));
    }
    if (p.loose) { settle(id); return asked(steps, then, k + 1); }
    if (p.fields) return askObject(id, () => asked(steps, then, k + 1));
    if (kindOf(p) === null) {
      const before = new Map(kept);
      for (const kind of kinds) {
        shared = kind;
        kept = new Map(before);
        if (kind === kinds[0]) asked(steps, then, k); else emitIf(scope, Un('!', T.i32, done), () => asked(steps, then, k));
      }
      shared = null;
      return;
    }
    const lists = [ id ], isList = s => s && s.key === undefined && !places.get(s.id).loose && !places.get(s.id).fields && kindOf(places.get(s.id)) !== null;
    while (isList(steps[k + 1])) lists.push(steps[++k].id);
    askLists(lists, () => asked(steps, then, k + 1));
  };

  // ---- the run itself
  // what a field or an element read or stored so far has, in a local of its own. The C compiler can't tell that a store
  // leaves the others as they are: one under another key, or into an array where this is a field, does
  let kept = new Map(), keeps = 0;
  const keep = (id, key, field, x) => {
    const t = nType(x) === T.i32 || nType(x) === T.u32 ? nType(x) : T.f64, l = local(scope, `#k${t === T.f64 ? '' : t === T.i32 ? 'i' : 'u'}_` + keeps++, t);
    assign(scope, l, x);
    kept.set(`${id} ${key}`, { l: numValue(l), key, field, kind: field ? null : kindOf(places.get(id)) });
    return numValue(l);
  };
  const stored = (key, field, kind) => {
    for (const [ k, x ] of kept) if (x.field === field && (field ? x.key === key : (x.kind === TYPES.array) === (kind === TYPES.array) && (kind !== TYPES.array || x.key === key || isNaN(x.key) || isNaN(key)))) kept.delete(k);
  };
  // one part of the run that may be skipped, or either of two: what both leave as it was
  const branch = (test, yes, no) => {
    const before = new Map(kept), after = [];
    const part = f => () => { kept = new Map(before); if (f() !== true) after.push(kept); };
    emitIf(scope, test, part(yes), no ? part(no) : null);
    if (!no) after.push(before);
    kept = new Map([ ...before ].filter(([ k, x ]) => after.every(m => m.get(k) === x)));
  };
  const load = x => {
    const id = placeId(x.object), { fields } = places.get(id);
    if (!fields && !x.computed) return lengthOf(id);
    const key = fields ? x.property.name : keys.get(x), had = kept.get(`${id} ${key}`);
    return had ? had.l : keep(id, key, !!fields, fields ? Load('f64', fieldAt(id, key), 0) : elementLoad(id, key));
  };
  const save = (x, v) => {
    const id = placeId(x.object), p = places.get(id), fields = !!p.fields, key = fields ? x.property.name : keys.get(x), kind = fields ? null : kindOf(p);
    stored(key, fields, kind);
    if (fields || kind === TYPES.array || kind === TYPES.float64array) v = keep(id, key, fields, v);
    if (fields) return stmt(scope, Store('f64', fieldAt(id, key), 0, v));
    const f = found.get(id), a = f.at.get(key);
    if (kind === TYPES.array) return stmt(scope, Call('porf_num_put', [ f.base, a.i, v ], T.none));
    const [ ctype ] = ctypeOf(kind), [ at, of ] = address(kind, f.base, a);
    stmt(scope, Store(viewed(ctype), at, of, ctype === 'f32' || ctype === 'f64' ? v : toUint32(scope, v)));
  };
  const mathOf = (x, args) => runMath(x) in RUN_MATH ? Un(runMath(x), T.f64, args[0]) : RUN_MANY.has(runMath(x)) ? args.reduce((a, b) => Call('porf_math_' + runMath(x), [ a, b ], T.f64)) : Call('porf_math_' + runMath(x), args, T.f64);
  const arithmetic = (op, l, r) => {
    if (op === '+') return Bin('+', T.f64, l, r);
    // (as V8 has it)
    if (op === '**' && nKind(r) === K.Const && r[N_A] === 2) { const v = reuse(scope, l); return Bin('*', T.f64, v, v); }
    return numericOp(scope, op, l, r);
  };
  const number = x => {
    switch (x.type) {
      case 'Literal': return Const(T.f64, x.value);
      case 'Identifier': return runConstant(x) !== null ? Const(T.f64, runConstant(x)) : vars.get(x.name).set ? numValue(shadow(x.name)) : values.get(x.name);
      case 'MemberExpression': return load(x);
      case 'UnaryExpression': return x.operator === '-' ? Un('neg', T.f64, number(x.argument)) : x.operator === '~' ? bitwiseOp(scope, '^', number(x.argument), Const(T.f64, -1)) : number(x.argument);
      case 'BinaryExpression': return arithmetic(x.operator, number(x.left), number(x.right));
      case 'ConditionalExpression': return known.has(x.test) ? number(known.get(x.test) ? x.consequent : x.alternate) : Select(truth(x.test), number(x.consequent), number(x.alternate));
      case 'LogicalExpression': { const l = reuse(scope, number(x.left)), r = number(x.right); return x.operator === '||' ? Select(isTrue(l), l, r) : Select(isTrue(l), r, l); }
      case 'CallExpression': return mathOf(x, x.arguments.map(number));
    }
  };
  // a value that is null, undefined or either
  const isNone = (v, x) => {
    const isNull = Bin('&&', T.i32, Bin('==', T.i32, JvType(v), Const(T.i32, TYPES.object)), Bin('==', T.f64, JvNum(v), Const(T.f64, 0))), isUndefined = Bin('==', T.i32, JvType(v), Const(T.i32, TYPES.undefined));
    const nothing = isNothing(x.right) ? x.right : x.left, none = x.operator.length === 2 ? Bin('||', T.i32, isNull, isUndefined) : nothing.type === 'Literal' ? isNull : isUndefined;
    return x.operator[0] === '!' ? Un('!', T.i32, none) : none;
  };
  const truth = x => {
    if (known.has(x)) return Const(T.i32, known.get(x) ? 1 : 0);
    if (x.type === 'BinaryExpression' && RUN_EQUAL.has(x.operator) && (isNothing(x.left) || isNothing(x.right))) {
      const of = isNothing(x.right) ? x.left : x.right;
      return isNone(of.type === 'Identifier' ? variable(of) : fieldValue(of), x);
    }
    if (asIs.has(x)) return JvTruthy(variable(x));
    if (x.type === 'BinaryExpression' && RUN_COMPARE.has(x.operator)) return Bin(x.operator.startsWith('==') ? '==' : x.operator.startsWith('!=') ? '!=' : x.operator, T.i32, number(x.left), number(x.right));
    if (x.type === 'LogicalExpression') return Bin(x.operator, T.i32, truth(x.left), truth(x.right));
    if (x.type === 'Literal' && typeof x.value === 'boolean') return Const(T.i32, x.value ? 1 : 0);
    if (x.type === 'UnaryExpression' && x.operator === '!') return Un('!', T.i32, truth(x.argument));
    if (x.type === 'Identifier' && vars.get(x.name).bool) return shadow(x.name);
    if (x.type === 'Identifier' && vars.get(x.name).asked) return values.get(x.name);
    if (x.type === 'MemberExpression' && !x.computed && x.property.name !== 'length' && fieldHow(x) !== 0) return fieldTruth(x);
    return isTrue(number(x));
  };
  // a variable that has objects, as it is
  const variable = x => ours(x.name) === T.jsval ? rawLocal(x.name) : once(coerceValue(generate(scope, { ...x, _tdzCheck: false }), T.jsval));
  const isTrue = x => { const d = reuse(scope, x); return Bin('||', T.i32, Bin('<', T.i32, d, Const(T.f64, 0)), Bin('>', T.i32, d, Const(T.f64, 0))); };
  // a field that is no number: a place, which its guard has, a boolean, or anything
  const fieldHow = x => { const { how } = places.get(placeId(x.object)).fields.get(x.property.name); return (how & (RUN_READ | RUN_WRITE)) !== 0 ? 0 : how; };
  const fieldValue = x => { const id = placeId(x.object), name = x.property.name; return Box(Load('f64', fieldAt(id, name), 0), Load('u8', fieldAt(id, name, 6), 0)); };
  const fieldTruth = x => (fieldHow(x) & RUN_FLAG) !== 0 ? Bin('!=', T.f64, Load('f64', fieldAt(placeId(x.object), x.property.name), 0), Const(T.f64, 0)) : JvTruthy(fieldValue(x));
  // set so far
  const now = new Set(), boxed = (name, x) => vars.get(name).bool ? Box(Convert(T.f64, x, CONVERT_SIGNED), Const(T.i32, TYPES.boolean)) : valNumber(x);
  // (in a loop: one that the turns hand on is given back after it, the others at once)
  const setNow = (name, v) => {
    const { inner, before, bool } = vars.get(name), numeric = numericLocal(name);
    assign(scope, shadow(name), bool || numeric === null ? v : coerceValue(v, numeric));
    if (inner || numeric !== null) return;
    if (!loop) now.add(name);
      else if (!before) assign(scope, Local(name, T.jsval), boxed(name, shadow(name)));
  };
  // the variables as the rest of the function has them
  const giveBack = () => {
    if (loop) { for (const [ name, v ] of vars) if (v.set && v.before && !v.inner && numericLocal(name) === null) assign(scope, Local(name, T.jsval), boxed(name, shadow(name))); return; }
    for (const name of now) {
      const p = places.get(name);
      if (!(p ?? vars.get(name)).inner) assign(scope, Local(name, T.jsval), p ? found.get(name).o : boxed(name, shadow(name)));
    }
  };
  // (isTruth, once it is known what the variables are)
  const isFlag = x => x.type === 'BinaryExpression' ? RUN_COMPARE.has(x.operator) : x.type === 'UnaryExpression' ? x.operator === '!' : x.type === 'LogicalExpression' ? isFlag(x.left) && isFlag(x.right)
    : x.type === 'Literal' ? typeof x.value === 'boolean' : x.type === 'Identifier' && !!vars.get(x.name)?.bool;
  const fieldIsFlag = x => !x.computed && (fieldHow(x) & RUN_FLAG) !== 0;
  const store = (l, v) => l.type === 'Identifier' ? setNow(l.name, v) : save(l, v);
  const carry = (name, x) => {
    if (x.type === 'ConditionalExpression') { branch(truth(x.test), () => carry(name, x.consequent), () => carry(name, x.alternate)); return; }
    assign(scope, Local(name, T.jsval), x.type === 'Literal' ? valNull() : found.get(placeId(x)).o);
  };
  const effect = e => {
    switch (e.type) {
      case 'SequenceExpression': for (const x of e.expressions) effect(x); break;
      case 'LogicalExpression': branch(e.operator === '&&' ? truth(e.left) : Un('!', T.i32, truth(e.left)), () => effect(e.right)); break;
      case 'ConditionalExpression': if (known.has(e.test)) { effect(known.get(e.test) ? e.consequent : e.alternate); break; } branch(truth(e.test), () => effect(e.consequent), () => effect(e.alternate)); break;
      case 'UpdateExpression': store(e.argument, Bin(e.operator[0], T.f64, number(e.argument), Const(T.f64, 1))); break;
      case 'AssignmentExpression': {
        const op = e.operator.slice(0, -1), { left: l } = e;
        if (l.type === 'Identifier' && carried.has(l.name)) { carry(l.name, e.right); break; }
        if (l.type === 'Identifier' ? vars.get(l.name).bool : fieldIsFlag(l)) {
          const v = truth(e.right);
          if (l.type === 'Identifier') setNow(l.name, v); else stmt(scope, Store('f64', fieldAt(placeId(l.object), l.property.name), 0, Convert(T.f64, v, CONVERT_SIGNED)));
        } else store(l, op === '' ? number(e.right) : arithmetic(op, number(l), number(e.right)));
      }
    }
  };
  let out, next;
  const end = () => { assign(scope, done, Const(T.i32, 1)); stmt(scope, Break(out)); };
  // true: what follows it is not reached
  const statement = x => {
    const m = mark(scope);
    let left = false;
    switch (x.type) {
      case 'VariableDeclaration': for (const { id, init } of x.declarations) {
        if (!init) continue;
        const of = id.type === 'ObjectPattern' ? placeId(init) : null;
        if (of !== null) { for (const { key, value } of id.properties) if (places.has(value.name)) now.add(value.name); else setNow(value.name, load({ object: init, property: key })); }
        else if (places.has(id.name)) now.add(id.name);
        else setNow(id.name, vars.get(id.name).bool ? truth(init) : number(init));
      } break;
      case 'BlockStatement': for (const y of x.body) left = statement(y) || left; break;
      case 'IfStatement': if (known.has(x.test)) { const y = known.get(x.test) ? x.consequent : x.alternate; left = !!y && !!statement(y); break; } branch(truth(x.test), () => statement(x.consequent), x.alternate ? () => statement(x.alternate) : null); break;
      case 'BreakStatement': case 'ContinueStatement': {
        left = true;
        if (!loop) { giveBack(); genStmt(scope, x); }
          else if (x.type === 'BreakStatement') end();
          else stmt(scope, Break(next));
      } break;
      case 'ReturnStatement': {
        let value = x.argument;
        while (value?.type === 'SequenceExpression') { for (const y of value.expressions.slice(0, -1)) effect(y); value = value.expressions.at(-1); }
        if (value && !(value.type === 'ThisExpression' || value.type === 'Identifier' && places.has(value.name) || value.type === 'Literal' && typeof value.value !== 'number')) {
          const v = isFlag(value) ? local(scope, '#r_flag', T.jsval) : local(scope, '#r_return', T.f64);
          (scope.locals[v[N_A]].metadata ??= {}).type = isFlag(value) ? TYPES.boolean : TYPES.number;
          assign(scope, v, isFlag(value) ? Box(Convert(T.f64, truth(value), CONVERT_SIGNED), Const(T.i32, TYPES.boolean)) : number(value));
          value = identNode(v[N_A]);
        }
        // (a finally's statements come next)
        if (scope.finallyStack?.length > 0) giveBack();
        generateReturn(scope, { type: 'ReturnStatement', argument: value });
        left = true;
        break;
      }
      case 'ExpressionStatement': effect(x.expression);
      // (TakenHeld and TakenMethod are guards)
    }
    release(scope, m);
    return left;
  };

  const start = () => { for (const [ name, v ] of vars) if (v.set && v.before && numericLocal(name) === null) assign(scope, shadow(name), values.get(name)); };
  const straight = () => {
    now.clear();
    start();
    for (const x of written) statement(x);
    if (returns) return;
    giveBack();
    assign(scope, done, Const(T.i32, 1));
  };
  const askIndexes = (varying, asks) => {
    // (what is kept of one that is also asked for its truth is only that)
    const kept = name => vars.get(name)?.asked || vars.get(name)?.bool ? undefined : values.get(name);
    for (const [ name, node ] of indexed) if ((loop !== null && setName(name)) === varying)
      ints.set(name, whole(varying ? numValue(shadow(name)) : kept(name) ?? valueOf(node, asks), asks));
  };
  const turns = () => {
    out = fresh(scope);
    // what no turn stores to is read before them
    const first = new Map(), ok = tmp(scope, T.i32);
    if (!hasStores) for (const [ k, x ] of kept) first.set(k, x);
    for (const [ id, p ] of places) if (p.fields && !placeVaries(id)) for (const [ name, f ] of p.fields)
      if ((f.how & RUN_READ) !== 0 && ![ ...places.values() ].some(q => ((q.fields?.get(name)?.how ?? 0) & (RUN_WRITE | RUN_FLAG)) !== 0)) { keep(id, name, true, Load('f64', fieldAt(id, name), 0)); first.set(`${id} ${name}`, kept.get(`${id} ${name}`)); }
    start();
    const varying = order.filter(stepVaries), unless = x => emitIf(scope, Un('!', T.i32, truth(x)), end);
    // a test that needs nothing asked first
    const isLead = x => find(x, y => y.type === 'MemberExpression' && (y.computed ? stepVaries({ id: placeId(y.object), key: keys.get(y) }) : placeVaries(placeId(y.object)))).length === 0;
    let lead = 0;
    if (loop.type !== 'dowhile') while (lead < tests.length && isLead(tests[lead])) lead++;
    const turn = collect(scope, () => {
      kept = new Map(first);
      for (const x of tests.slice(0, lead)) unless(x);
      assign(scope, ok, Const(T.i32, 0));
      const asks = [];
      askIndexes(true, asks);
      // (there once for each kind of list where that is asked in the turn)
      const inside = () => {
        next = fresh(scope);
        if (loop.type !== 'dowhile') for (const x of tests.slice(lead)) unless(x);
        assign(scope, ok, Const(T.i32, 1));
        stmt(scope, BlockStmt(collect(scope, () => { for (const x of written) statement(x); }), next));
        kept = new Map(first);
        if (loop.type === 'dowhile') for (const x of tests) unless(x);
        for (const x of loop.update) statement(x);
      };
      if (asks.length === 0) asked(varying, inside); else emitIf(scope, all(asks), () => asked(varying, inside));
      emitIf(scope, Un('!', T.i32, ok), () => stmt(scope, Break(out)));
    });
    stmt(scope, Loop(null, null, turn, out));
    giveBack();
  };
  const run = () => {
    const asks = [];
    for (const x of held.values()) asks.push(Bin('==', T.i32, JvType(once(coerceValue(generate(scope, early(x, asks)), T.jsval))), Const(T.i32, TYPES.function)));
    for (const p of places.values()) if (p.node) early(p.node, asks);
    for (const [ name, v ] of vars) if (v.before) values.set(name, v.bool || v.asked ? truthOf(v, asks) : valueOf(v.node, asks));
    askIndexes(false, asks);
    emitIf(scope, all(asks), () => asked(order.filter(s => !stepVaries(s)), loop ? turns : straight));
  };
  if (loop && [ ...places.values() ].some(p => p.fields)) {
    // (once more with what was learnt)
    const enough = fresh(scope);
    stmt(scope, Loop(null, null, collect(scope, () => {
      assign(scope, again, Const(T.i32, 0));
      run();
      emitIf(scope, Bin('||', T.i32, done, Un('!', T.i32, again)), () => stmt(scope, Break(enough)));
    }), enough));
  } else run();
  // what is known of the fields stored
  const names = new Set([ ...places.values() ].flatMap(p => [ ...p.fields ?? [] ].filter(([ , f ]) => (f.how & (RUN_WRITE | RUN_FLAG)) !== 0).map(([ name ]) => name)));
  if (names.size > 0) markStores(curBlock(scope).at(-1), [ ...names ].map(name => JvPtr(makeString(scope, name))));
  const usual = If(Un('!', T.i32, done), asUsual);
  stmt(scope, usual);
  // (render.js, renderFunc: of its own where it is all of the function)
  if (!loop) scope.usual = usual;
  if (!loop && scope.way) scope.way.runs.push({ list: curBlock(scope), from, to: curBlock(scope).length, usual: asUsual });
};

// ---- The fast way through a loop (PORF_NO_FAST_WAYS)
// A loop of numbers, elements and fields that no single run covers (it has loops in it, or calls, or asks for elements half
// way through a turn) is made twice, the second time knowing more. The fast way stands at the start of the ordinary turn
// and does whole turns of its own. What it has asked holds from there on: where something it asks is not so, it leaves
// for good, to the same statement in the ordinary turn (which has a mark before each), and the next turn begins in the fast
// way again. Both have the same variables, so nothing is handed over; what the statements since the mark have set is
// put back first (undo).
// A statement it can't do is done in the ordinary way in between (opaque), and what was known of objects is forgotten
class Unfit extends Error {}
// marks that something jumps to: nothing found before them holds after them (rereads.js)
const wayMark = (scope, node) => {
  const { way } = scope;
  if (!way || way.marks.has(node)) return;
  const at = BlockStmt([], freshRare(scope));
  way.marks.set(node, at);
  stmt(scope, at);
};
const WAY_LOOPS = new Set([ 'ForStatement', 'WhileStatement', 'DoWhileStatement', 'ForOfStatement' ]);
const isCall = x => x.type === 'CallExpression' && runMath(x) === '' || x.type === 'NewExpression' || x.type === 'TaggedTemplateExpression';

// decl's fast way, for the loop that breaks at out: statements, or null
const fastWay = (scope, decl, type, way, out) => {
  const refused = new Set(), m = mark(scope), loopsAround = depth.length, blocks = scope.blockStack.length;
  for (let k = 0; k < 40; k++) {
    try {
      return fastWayOnce(scope, decl, type, way, out, refused);
    } catch (e) {
      if (!(e instanceof Unfit) || e.at === undefined || refused.has(e.at)) { if (e instanceof Unfit) { way.why = e.message; return null; } throw e; }
      if (process.env.WAYLOG) (way.refusals ??= []).push(e.message);
      refused.add(e.at);
    } finally { release(scope, m); depth.length = loopsAround; scope.blockStack.length = blocks; }
  }
  return null;
};

const fastWayOnce = (scope, decl, type, way, out, refused) => {
  const { marks } = way, owner = thisOwner(scope)?._ownerClass ?? null;
  const unfit = why => { throw new Unfit(why); };
  const u32 = x => Const(T.u32, x), all = xs => xs.reduce((a, b) => Bin('&&', T.i32, a, b));
  const stats = { uses: 0, opaque: 0, exits: 0 }, tables = [], putKinds = new Map();
  let ids = 0;

  // ---- statements as they are done here
  way.effects = new Map();
  const lists = way.lists ??= new Map();
  const stepsOf = node => { if (!lists.has(node)) lists.set(node, taken(scope, node, owner).flatMap(apart)); return lists.get(node); };
  // a test, and what is done before it is known: [ steps, test ]
  // for (x of list) as a loop with an index
  const ofs = way.ofs ??= new Map(), ofOf = node => {
    if (ofs.has(node)) return ofs.get(node);
    const at = way.loops.get(node.body), { left } = node;
    let of = null;
    if (at && !node.await && left.type === 'VariableDeclaration' && left.kind !== 'using' && !definedKeys.has('#arrayIterator')) {
      const r = { type: 'Identifier', name: '#r' + at.id, _taken: true, _slot: at.root, _from: node.right }, i = { type: 'Identifier', name: '#c' + at.id, _taken: true, _slot: at.counter };
      const member = (property, computed) => ({ type: 'MemberExpression', object: r, property, computed, optional: false });
      of = { at, r, i, test: { type: 'BinaryExpression', operator: '<', left: i, right: member({ type: 'Identifier', name: 'length' }, false) },
        bind: { ...left, declarations: [ { ...left.declarations[0], init: member(i, true) } ] }, step: { type: 'ExpressionStatement', expression: { type: 'UpdateExpression', operator: '++', argument: i } } };
    }
    ofs.set(node, of);
    return of;
  };
  // (for ([ x, y ] of list) has no variable of its own)
  if (type === 'forof' && !ofOf(decl)) return null;
  const bindOf = node => node.type === 'ForOfStatement' ? [ ofOf(node).bind, ofOf(node).step ] : [];
  const testOf = node => {
    if (node.type === 'ForOfStatement') return [ [], ofOf(node).test ];
    if (!node.test) return [ [], null ];
    if (!hasStep(node.test) && find(node.test, isCall).length === 0) return [ [], node.test ];
    if (!lists.has(node)) {
      const id = { type: 'Identifier', name: `#way${wayTests++}`, _taken: true };
      lists.set(node, [ taken(scope, { type: 'VariableDeclaration', kind: 'const', declarations: [ { type: 'VariableDeclarator', id, init: node.test } ] }, owner).flatMap(apart), id ]);
    }
    return lists.get(node);
  };
  const updateOf = node => { if (!node.update) return []; const u = way.updates ??= new Map(); if (!u.has(node)) u.set(node, { type: 'ExpressionStatement', expression: node.update }); return stepsOf(u.get(node)); };
  // a switch over what can be asked again, whose cases don't run into each other, as if and else (of the same statements)
  const cased = node => {
    const all = way.cases ??= new Map();
    if (!all.has(node)) all.set(node, casesOf(node));
    return all.get(node);
  };
  const casesOf = ({ discriminant, cases }) => {
    const steady = x => x.type === 'Identifier' || x.type === 'ThisExpression' || x.type === 'MemberExpression' && !x.optional && steady(x.object) && (!x.computed || x.property.type === 'Literal' || x.property.type === 'Identifier');
    const breaks = x => !!x && typeof x === 'object' && (Array.isArray(x) ? x.some(breaks) : x.type === 'BreakStatement' && !x.label || !WAY_LOOPS.has(x.type) && x.type !== 'SwitchStatement' && Object.keys(x).some(k => k[0] !== '_' && breaks(x[k])));
    if (!steady(discriminant) || cases.length === 0 || cases.length > 16) return null;
    const groups = [];
    let tests = [], other = null;
    for (const [ i, { test, consequent } ] of cases.entries()) {
      if (test && !(test.type === 'Literal' && (typeof test.value === 'number' || typeof test.value === 'string'))) return null;
      tests.push(test);
      const isLast = i === cases.length - 1;
      if (consequent.length === 0 && !isLast) continue;
      const list = consequent.length === 1 && consequent[0].type === 'BlockStatement' ? consequent[0].body : consequent, last = list.at(-1), ends = last?.type === 'BreakStatement' && !last.label;
      if (!ends && !isLast && !(last && runLeaves(last)) || breaks(ends ? list.slice(0, -1) : list)) return null;
      const body = { type: 'BlockStatement', body: ends ? list.slice(0, -1) : list };
      if (tests.includes(null)) other = body; else groups.push([ tests, body ]);
      tests = [];
    }
    const is = test => ({ type: 'BinaryExpression', operator: '===', left: discriminant, right: test });
    return groups.reduceRight((rest, [ of, consequent ]) => ({ type: 'IfStatement', test: of.map(is).reduce((left, right) => ({ type: 'LogicalExpression', operator: '||', left, right })), consequent, alternate: rest }), other);
  };
  const isOpaque = node => refused.has(node) || (node.type === 'SwitchStatement' ? !cased(node) : node.type === 'ForOfStatement' ? !ofOf(node) : ![ 'VariableDeclaration', 'ExpressionStatement', 'BlockStatement', 'IfStatement', 'ReturnStatement', 'BreakStatement', 'ContinueStatement', 'EmptyStatement', 'ForStatement', 'WhileStatement', 'DoWhileStatement' ].includes(node.type))
    || (node.type === 'BreakStatement' || node.type === 'ContinueStatement') && !!node.label;
  const bodyOf = node => node.type === 'BlockStatement' ? node.body : [ node ];

  // ---- which variables have numbers here, which booleans: by what is done with them, and what they are given
  const NEVER = 1, NUMBER = 2, MAYBE = 4, uses = new Map(), given = new Map();
  const say = (x, how) => { if (x?.type === 'Identifier') uses.set(x.name, (uses.get(x.name) ?? 0) | how); };
  const nodes = way.nodes = new Map();
  const give = (x, by) => { if (x.type === 'Identifier') { if (x._resolvedVariable) nodes.set(x.name, x); if (!given.has(x.name)) given.set(x.name, new Set()); given.get(x.name).add(by); } };
  const isText = x => x.type === 'Literal' && typeof x.value === 'string' || x.type === 'TemplateLiteral' || x.type === 'BinaryExpression' && x.operator === '+' && (isText(x.left) || isText(x.right));
  const scan = list => find(list, x => {
    switch (x.type) {
      case 'BinaryExpression':
        if ([ '===', '!==', '==', '!=' ].includes(x.operator)) { if (isNothing(x.left) || isNothing(x.right) || isText(x.left) || isText(x.right)) { say(x.left, NEVER); say(x.right, NEVER); } else { if (isNumeric(x.left)) say(x.right, MAYBE); if (isNumeric(x.right)) say(x.left, MAYBE); } }
          else if (NUMBER_OPERATORS.has(x.operator)) { const how = isText(x) ? NEVER : x.operator === '+' || RUN_COMPARE.has(x.operator) ? MAYBE : NUMBER; say(x.left, how); say(x.right, how); }
        break;
      case 'UpdateExpression': say(x.argument, NUMBER); break;
      case 'UnaryExpression': if (x.operator === '-' || x.operator === '+' || x.operator === '~') say(x.argument, NUMBER); break;
      case 'AssignmentExpression': if (x.operator !== '=') { say(x.left, x.operator === '+=' ? MAYBE : NUMBER); say(x.right, x.operator === '+=' ? MAYBE : NUMBER); if (x.operator === '+=' && isText(x.right)) say(x.left, NEVER); } else give(x.left, x.right); break;
      case 'VariableDeclarator': if (x.init) give(x.id, x.init); break;
      case 'MemberExpression': say(x.object, NEVER); if (x.computed) say(x.property, MAYBE); break;
      case 'CallExpression': if (runMath(x) !== '') x.arguments.forEach(y => say(y, NUMBER)); break;
    }
    return false;
  });
  const isNumeric = (x, seen = new Set()) => {
    switch (x.type) {
      case 'Literal': return typeof x.value === 'number';
      case 'UnaryExpression': return x.operator === '-' || x.operator === '+' || x.operator === '~';
      case 'UpdateExpression': return true;
      case 'BinaryExpression': return x.operator === '+' ? isNumeric(x.left, seen) || isNumeric(x.right, seen) : NUMBER_OPERATORS.has(x.operator) && !RUN_COMPARE.has(x.operator);
      case 'CallExpression': return runMath(x) !== '';
      case 'ConditionalExpression': return isNumeric(x.consequent, seen) || isNumeric(x.alternate, seen);
      case 'LogicalExpression': return isNumeric(x.left, seen) && isNumeric(x.right, seen);
      case 'MemberExpression': return !x.computed && x.property.name === 'length';
      case 'Identifier': {
        if (runConstant(x) !== null || !x._taken && scope.locals[x.name] && [ T.f64, T.i32, T.i64 ].includes(scope.locals[x.name].type)) return true;
        const how = uses.get(x.name) ?? 0;
        if ((how & NEVER) !== 0 || seen.has(x.name)) return false;
        seen.add(x.name);
        return (how & (NUMBER | MAYBE)) !== 0 || [ ...given.get(x.name) ?? [] ].some(y => isNumeric(y, seen));
      }
    }
    return false;
  };
  const isFlag = (x, seen = new Set()) => x.type === 'BinaryExpression' ? RUN_COMPARE.has(x.operator) : x.type === 'UnaryExpression' ? x.operator === '!' : x.type === 'LogicalExpression' ? x.operator !== '??' && isFlag(x.left, seen) && isFlag(x.right, seen)
    : x.type === 'ConditionalExpression' ? isFlag(x.consequent, seen) && isFlag(x.alternate, seen) : x.type === 'Literal' ? typeof x.value === 'boolean'
    : x.type === 'Identifier' && !seen.has(x.name) && (seen.add(x.name), (given.get(x.name)?.size ?? 0) > 0 && [ ...given.get(x.name) ].every(y => isFlag(y, seen)) || getNodeType(scope, x) === TYPES.boolean);
  const kindOfVar = x => isNumeric(x) ? 'number' : isFlag(x) ? 'boolean' : 'any';

  // ---- what is known on the way (env): vals: which value (f) a variable, or a value's field or element, has; facts: what
  // was asked of a value; nums: which variables are known to have a number or a boolean; vers: which of its values a variable
  // has; ints: an index as an integer; within: where elements are in range; kept: numbers that were read or stored
  let env = { vals: new Map(), facts: new Map(), nums: new Map(), vers: new Map(), ints: new Map(), within: new Set(), kept: new Map(), epoch: 0 };
  const copy = e => ({ vals: new Map(e.vals), facts: new Map(e.facts), nums: new Map(e.nums), vers: new Map(e.vers), ints: new Map(e.ints), within: new Set(e.within), kept: new Map(e.kept), epoch: e.epoch });
  const sameIn = (m, ...others) => new Map([ ...m ].filter(([ k, v ]) => others.every(o => o.get(k) === v)));
  // after ways that began with before and ended as ends
  const meet = (before, ends) => {
    const same = ends.every(e => e.epoch === before.epoch), e = copy(before);
    e.vals = sameIn(before.vals, ...ends.map(x => x.vals));
    e.facts = same ? new Map(before.facts) : lasting(before.facts);
    e.within = same ? new Set(before.within) : new Set();
    e.kept = sameIn(before.kept, ...ends.map(x => x.kept));
    e.epoch = same ? before.epoch : ++ids;
    e.nums = ends.length === 0 ? e.nums : sameIn(ends[0].nums, ...ends.slice(1).map(x => x.nums));
    for (const end of ends) for (const [ name, v ] of end.vers) if (before.vers.get(name) !== v) e.vers.set(name, ++ids);
    return e;
  };
  // (what a value is stays, whatever happens to what it has)
  const lasting = facts => process.env.PORF_NO_LASTING ? new Map() : new Map([ ...facts ].map(([ f, { ptr, kind, was = kind } ]) => [ f, { ptr, was } ]).filter(([ , x ]) => x.ptr !== undefined || x.was !== undefined));
  // names of what is assigned once
  const steady = new Set();
  const factsOf = f => env.facts.get(f) ?? {}, know = (f, more) => { env.facts.set(f, { ...factsOf(f), ...more }); return env.facts.get(f); };
  // the list of statements that is being done without a test since: what is asked at its start is asked for all of it
  let here = Symbol();

  // ---- leaving
  // to: the mark, undo: what puts back what was set since, saved: which variables, pend: numbers not yet sure to be some, done:
  // whether something was stored (then the next statement begins another)
  let group = null, asking = '';
  const leave = () => {
    if (!group.to) unfit('nowhere to go back to');
    if (group.stuck) unfit('something was stored in a branch');
    for (let i = group.undo.length - 1; i >= 0; i--) stmt(scope, group.undo[i]);
    joined.add(group.to);
    stats.exits++;
    // WAYSTAT: how often each is taken (printed at the end), what each is
    if (process.env.WAYSTAT) { stmt(scope, Call('porf_way_count', [ Const(T.i32, ++wayExits) ], T.none)); process.stderr.write(`EXIT ${wayExits} ${scope.name} ${asking} ${new Error().stack.split('\n').slice(2, 9).map(l => /at (\w+)/.exec(l)?.[1]).filter(l => l && ![ 'collect', 'emitIf', 'ask', 'Array' ].includes(l)).slice(0, 3)}\n`); }
    stmt(scope, Break(group.to[N_B]));
  };
  const ask = cond => {
    if (!group?.to) unfit('nowhere to go back to');
    emitIf(scope, Un('!', T.i32, cond), leave);
  };
  const sure = () => {
    if (group === null || group.pend.length === 0) return;
    const p = group.pend;
    group.pend = [];
    while (p.length > 1) p.push(Call('porf_num_both', p.splice(0, 2), T.f64));
    ask(Call('porf_num_ok', p, T.i32));
  };
  const begin = to => {
    if (!to) { if (group === null || group.done) unfit('no mark'); return; }
    if (group !== null) { if (!group.done && group.undo.length < 12) return; sure(); }
    group = { to, undo: [], saved: new Set(), pend: [], done: false };
  };
  const anew = to => { sure(); group = { to, undo: [], saved: new Set(), pend: [], done: false }; };

  // ---- variables
  // (where one is declared its node doesn't say which it is)
  const own = (x, declared = false) => x._taken || (declared || x._resolvedVariable != null) && !x._withs && x._resolvedVariable?.scope.type !== 'Program' && !scope.closureOwnLocals?.[x.name] && !scope.closureCaptures?.[x.name];
  const verOf = name => env.vers.get(name) ?? 0;
  const slotOf = (x, kind) => {
    if (x._slot) return x._slot;
    if (x._taken) return local(scope, '#w' + (kind === 'number' ? 'n' : kind === 'boolean' ? 'b' : 'v') + '_' + x.name, kind === 'number' ? T.f64 : kind === 'boolean' ? T.i32 : T.jsval);
    const l = scope.locals[x.name];
    return l === undefined ? unfit('no local ' + x.name) : l.type === T.i64 && l.metadata?.storageBits ? BoundedLocal(x.name, l.metadata.storageBits) : Local(x.name, l.type);
  };
  const isNumberType = t => t === T.f64 || t === T.i32 || t === T.i64;
  const readVar = x => {
    if (x._withs) unfit('with');
    if (x._taken) return slotOf(x, kindOfVar(x));
    if (x._tdzCheck && !env.nums.has('tdz ' + x.name)) { ask(Bin('!=', T.i32, tdzFlag(scope, x.name), Const(T.i32, 0))); env.nums.set('tdz ' + x.name, 'set'); }
    return own(x) && scope.locals[x.name] ? slotOf(x) : generate(scope, { ...x, _tdzCheck: false });
  };
  // what the variable is given, as an integer, where it is used in an index: [ i, most ]
  const intOf = (x, by) => {
    if (!way.indexNames.has(x.name) || !own(x, true) || [ T.i32, T.i64 ].includes(nType(slotOf(x, 'number')))) return null;
    const at = by.type === 'Identifier' || by.type === 'BinaryExpression' ? indexOf(by) : wholeOf(number(by));
    return at && [ reuse(scope, at[0]), at[1] ];
  };
  const put = (x, declared, kind, v, f = null, int = null) => {
    if (x.type !== 'Identifier' || !own(x, declared) || x._tdz || declared && x._tdzCheck || !x._taken && !declared && (x._selfBinding || ![ 'let', 'var', 'param' ].includes(x._resolvedVariable.kind))) unfit('sets ' + x.name);
    const l = slotOf(x, kindOfVar(x)), t = nType(l), { name } = x;
    if (x._taken && kindOfVar(x) !== kind) unfit(`${name} is ${kind}, not ${kindOfVar(x)}`);
    if (!x._taken && t !== T.jsval && kind !== 'number') unfit(name + ' has room for a number only');
    if (!x._taken && !declared && !group.saved.has(name)) { group.saved.add(name); group.undo.push(Assign(l, tmp(scope, t, l))); }
    assign(scope, l, t === T.jsval ? kind === 'number' ? valNumber(v) : kind === 'boolean' ? Box(Convert(T.f64, v, CONVERT_SIGNED), Const(T.i32, TYPES.boolean)) : v : kind === 'number' ? coerceValue(v, t) : v);
    putKinds.set(name, putKinds.has(name) && putKinds.get(name) !== kind ? 'any' : kind);
    env.vers.set(name, ++ids);
    if (int) env.ints.set(`${name}@${ids}`, int);
    if (kind === 'any') env.nums.delete(name); else env.nums.set(name, kind);
    if (f) env.vals.set('v ' + name, f); else env.vals.delete('v ' + name);
  };

  // ---- values that things are taken from
  const newValue = o => ({ id: ++ids, o });
  const valueFor = (key, make) => { let f = env.vals.get(key); if (!f) env.vals.set(key, f = newValue(tmp(scope, T.jsval, make()))); return f; };
  const isField = x => !x.computed && !x.optional && x.property.type === 'Identifier' && ctHash(x) !== null;
  const value = x => { const f = valueOf(x); f.x ??= x; return f; };
  const valueOf = x => {
    switch (x.type) {
      case 'ThisExpression':
        if (x._classThis || x._derivedThis || scope.overrideThis || scope.ast?._thisBinding) unfit('this');
        return valueFor('this', () => coerceValue(generate(scope, x), T.jsval));
      case 'Identifier': {
        if (runConstant(x) !== null || isNothing(x) || kindOfVar(x) === 'number') unfit(x.name + ' is no place');
        if (givenOnce(x) && !process.env.PORF_NO_LASTING) steady.add('v ' + x.name); else steady.delete('v ' + x.name);
        return valueFor('v ' + x.name, () => coerceValue(readVar(x), T.jsval));
      }
      case 'MemberExpression': {
        if (x.computed) {
          const e = element(x, false);
          if (e.kind !== TYPES.array) unfit('a number has nothing');
          const had = env.vals.get(`${e.f.id}[${e.key}`);
          if (had) return had;
          const f = valueFor(`${e.f.id}[${e.key}`, () => Call('porf_place_at', [ e.base, e.i ]));
          ask(Bin('!=', T.i32, JvType(f.o), Const(T.i32, TYPES.undefined)));
          return f;
        }
        if (!isField(x) || x.property.name === 'length') unfit('field');
        const f = value(x.object), key = `${f.id}.${x.property.name}`;
        if (env.vals.has(key)) return env.vals.get(key);
        const at = field(f, x.property.name, 0), v = valueFor(key, () => Box(at.load('f64', 4), at.load('u8', 6)));
        v.from = { f, name: x.property.name, asked: factsOf(f).asked };
        return v;
      }
    }
    return unfit('value ' + x.type);
  };

  // the loops around: the labels of their break and continue, and the fields they store anything to
  const loops = [];

  // ---- objects: a table of the fields asked of one, whose place and types were learnt from one that came by. It is asked where
  // the first field is, for those too that come after it in the same list
  // Fields asked in the list the table was opened in must be there and are asked with it (their types too: all at once, or
  // each by itself where they are few). One asked elsewhere, in a branch, may be missing, and its type is asked there
  const FEW = 4;
  // the type f must have: whether it is asked with the fields of the object f was read from
  const typedThere = ({ from }, want) => {
    const fact = from && env.facts.get(from.f), asked = fact?.asked, had = fact?.typed?.get(from.name);
    if (!asked || asked !== from.asked || asked.block !== here || asked.changed.has(from.name) || loops.slice(asked.loops).some(l => l.places.has(from.name))) return false;
    if (had !== undefined) return had === want;
    if (asked.wants.has(from.name)) return asked.wants.get(from.name) === want;
    asked.wants.set(from.name, want);
    from.f.table.fields.get(from.name).must = true;
    know(from.f, { typed: new Map(fact.typed).set(from.name, want) });
    return true;
  };
  const openTable = f => {
    // (one that was opened before something opaque is asked again)
    let t = f.table;
    if (!t) {
      const bytes = new Array(48).fill(0);
      bytes.fill(0xff, 0, 4);
      tables.push(t = f.table = { bytes, entry: DataRef(dataSeg(unitOf(scope), null, bytes)), fields: new Map(), asked: [], places: [], others: [], of: f.x });
    }
    const { entry } = t, fact = factsOf(f);
    // (0 while a variable has no value yet: no shape there either)
    const ptr = fact.ptr ?? tmp(scope, T.u32, surely(f.x) === TYPES.object || typedThere(f, TYPES.object) ? JvPtr(f.o) : Select(Bin('==', T.i32, JvType(f.o), Const(T.i32, TYPES.object)), JvPtr(f.o), u32(0)));
    emitIf(scope, Bin('!=', T.u32, Load('u32', entry, 0), Load('u16', ptr, 6)), () => {
      const has = Bin('!=', T.i32, Call('porf_way_has', [ Load('i64', entry, 8), Load('u16', ptr, 6) ], T.i32), Const(T.i32, 0));
      t.others.push(has);
      emitIf(scope, Bin('==', T.i32, has, Const(T.i32, 0)), () => {
        exprStmt(scope, builtinCall(scope, '__Porffor_object_wayMiss', [ f.o, entry ]));
        leave();
      });
    });
    const base = tmp(scope, T.u32, Load('u32', ptr, 12)), at = BlockStmt([]), out = collect(scope, leave);
    stmt(scope, at);
    const asked = { at, out, base, block: here, loops: loops.length, wants: new Map(), changed: new Set() };
    t.asked.push(asked);
    know(f, { ptr, base, asked, typed: new Map(), there: new Set() });
    return t;
  };
  // (a constant once all of the table's fields are known, where the program's layouts agree)
  const placed = (t, name, base, of, make) => {
    const node = make(Bin('+', T.u32, base, Load('u16', t.entry, 48 + t.fields.get(name).k * 12 + of)));
    t.places.push({ node, name, base, of });
    return node;
  };
  const typeIs = (t, name, base, want) => Bin('==', T.i32, placed(t, name, base, 6, at => Load('u8', at, 0)), Const(T.i32, want));
  // where the value (4) or the type (6) of a field is. want: the type it must have
  const field = (f, name, want, write = false) => {
    stats.uses++;
    if (!factsOf(f).asked) openTable(f);
    const { entry, fields, places } = f.table, { asked, base, typed, there } = factsOf(f);
    let e = fields.get(name);
    const isNew = !e;
    if (isNew) { if (fields.size >= 40) unfit('too many fields'); fields.set(name, e = { k: fields.size, write: false, must: false }); }
    e.write ||= write;
    const { k } = e, isHere = asked.block === here;
    // (a type that a loop around stores is asked in the loop)
    const steady = !asked.changed.has(name) && !loops.slice(asked.loops).some(l => l.places.has(name));
    if (isHere) {
      e.must = true;
      if (want !== 0 && typed.get(name) !== want) { if (steady && !asked.wants.has(name)) asked.wants.set(name, want); else ask(typeIs(f.table, name, base, want)); know(f, { typed: new Map(typed).set(name, want) }); }
    } else {
      if (!e.must && !there.has(name)) {
        const is = Load('u16', entry, 48 + k * 12 + 4), node = Bin('!=', T.i32, is, Const(T.i32, 0));
        places.push({ node: is, name, base: null });
        ask(node);
        know(f, { there: new Set(there).add(name) });
      }
      if (want !== 0 && typed.get(name) !== want) { ask(typeIs(f.table, name, base, want)); know(f, { typed: new Map(factsOf(f).typed).set(name, want) }); }
    }
    const t = f.table;
    return { load: (ctype, of) => placed(t, name, base, of, at => Load(ctype, at, 0)), store: (ctype, of, v) => placed(t, name, base, of, at => Store(ctype, at, 0, v)) };
  };
  // a field of that name may have another type now, whichever object it is
  const untyped = name => { for (const { asked } of env.facts.values()) asked?.changed.add(name); for (const [ y, fact ] of env.facts) if (fact.typed?.has(name)) { const typed = new Map(fact.typed); typed.delete(name); env.facts.set(y, { ...fact, typed }); } };
  const askMethod = (f, name, func) => {
    const fact = factsOf(f);
    if (fact.methods?.get(name) === func) return;
    const m = runMethods(scope, new Map([ [ name, func ] ]));
    func.referenced = true;
    const ptr = fact.ptr ?? tmp(scope, T.u32, Select(Bin('==', T.i32, JvType(f.o), Const(T.i32, TYPES.object)), JvPtr(f.o), u32(0)));
    const holder = tmp(scope, T.u32, Load('u32', m, 4));
    emitIf(scope, Un('!', T.i32, all([ Bin('==', T.u32, Load('u32', m, 0), Load('u16', ptr, 6)), Bin('==', T.u32, Load('u32', m, 8), Load('u16', holder, 6)) ])), () => {
      exprStmt(scope, builtinCall(scope, '__Porffor_object_wayMethodMiss', [ f.o, m ]));
      leave();
    });
    const slots = tmp(scope, T.u32, Load('u32', holder, 12)), where = of => Bin('+', T.u32, slots, Load('u16', m, 20 + of));
    ask(all([ Bin('==', T.i32, Load('u8', where(6), 0), Const(T.i32, TYPES.function)), Bin('==', T.u32, Load('u32', JvPtr(Box(Load('f64', where(4), 0), Const(T.i32, TYPES.function))), 0), FuncIdx(func.index)) ]));
    know(f, { ptr, methods: new Map(fact.methods).set(name, func) });
  };

  // ---- lists
  const list = (f, x) => {
    const had = factsOf(f);
    if (had.kind !== undefined) return had;
    if (had.asked) unfit('both a list and an object');
    const kind = getNodeType(scope, x) ?? kindOfList(x, owner) ?? TYPES.array;
    if (!isRunList(kind)) unfit('no list');
    if (kind !== TYPES.array) typeUsed(scope, kind);
    if (had.was !== kind && !typedThere(f, kind)) ask(surely(f.x) === kind ? Bin('!=', T.i32, JvPtr(f.o), u32(0)) : Bin('==', T.i32, JvType(f.o), Const(T.i32, kind)));
    // -1 where it has to be worked out
    if (kind !== TYPES.array) ask(Bin('>', T.i32, LenGet(JvPtr(f.o)), Const(T.i32, -1)));
    // (nothing done here changes its length. limit: how many elements are there to be read)
    const len = tmp(scope, T.u32, Convert(T.u32, LenGet(JvPtr(f.o)), 0));
    return know(f, { kind, base: tmp(scope, T.u32, Load('u32', JvPtr(f.o), 4)), len, limit: kind !== TYPES.array ? len : null, writable: false, room: null });
  };
  // (an array has room for as many as its length says, unless that is past 2 ** 24: porf_arr_set_len)
  const limitOf = f => {
    const { len, limit } = factsOf(f);
    return limit ?? know(f, { limit: tmp(scope, T.u32, Select(Bin('<', T.i32, len, u32(ROOM_SURE)), len, u32(0))) }).limit;
  };
  // (as many as the list being done needs in the end)
  const roomFor = (f, k) => {
    const { room, len, kind } = factsOf(f);
    if (room === null || k > room.most && room.block !== here) {
      const most = [ ...u32(kind === TYPES.array ? k + 1 : k) ];
      ask(kind === TYPES.array ? Bin('<', T.i32, Bin('-', T.u32, len, most), u32(ROOM_SURE - 65536)) : Bin('>', T.i32, len, most));
      know(f, { room: { most: k, block: here, node: most } });
    } else if (k > room.most) { room.most = k; room.node[N_A] = kind === TYPES.array ? k + 1 : k; }
  };
  const element = (x, write) => {
    if (x.optional) unfit('?.');
    const f = value(x.object), { kind, base } = list(f, x.object), isArray = kind === TYPES.array;
    if (write && kind === TYPES.uint8clampedarray) unfit('clamped');
    stats.uses++;
    let i, key;
    if (x.property.type === 'Literal') {
      const k = x.property.value;
      if (!Number.isInteger(k) || k < 0 || k >= 65536) unfit('index');
      key = String(k);
      i = Const(T.i64, k);
      roomFor(f, k);
    } else {
      const at = index(x.property);
      key = at.key;
      i = Convert(T.i64, at.i, 0);
      if (!env.within.has(`${f.id} ${key}`)) {
        ask(Bin('<', T.i32, at.i, Convert(T.u64, limitOf(f), 0)));
        env.within.add(`${f.id} ${key}`);
      }
    }
    // its room has its top bit where stores ask first
    if (write && isArray && !factsOf(f).writable) { ask(Bin('>=', T.i32, Load('i32', JvPtr(f.o), 8), Const(T.i32, 0))); know(f, { writable: true }); }
    return { f, kind, base, i, key, fixed: x.property.type === 'Literal' ? x.property.value : null };
  };
  const address = ({ kind, base, i, fixed }) => fixed !== null ? [ base, 4 + fixed * typedArrayElements[kind][1] ] : [ Bin('+', T.u64, Convert(T.u64, base, 0), Bin('*', T.u64, Convert(T.u64, i, 0), Const(T.u64, typedArrayElements[kind][1]))), 4 ];

  // ---- an index as an integer: [ i: a u64 past every list if it is none, key: which value it is ]
  const index = x => {
    const key = keyOf(x), had = env.ints.get(key);
    if (had) return { i: had[0], key };
    const at = indexOf(x) ?? whole(number(x)), i = reuse(scope, at[0]);
    env.ints.set(key, [ i, at[1] ]);
    return { i, key };
  };
  const wholeOf = d => { const int = exactInt(d, true); return int && [ Convert(T.u64, reuse(scope, int[0]), 0), 2 ** int[1] ]; };
  const whole = d => {
    const int = wholeOf(d);
    if (int) return int;
    sure();
    const v = reuse(scope, d), i = tmp(scope, T.i32, Convert(T.i32, v, CONVERT_SIGNED));
    ask(Bin('==', T.f64, v, Convert(T.f64, i, CONVERT_SIGNED)));
    return [ Convert(T.u64, Convert(T.i64, i, CONVERT_SIGNED), 0), 2 ** 31 ];
  };
  const indexOf = x => {
    if (x.type === 'Identifier' && runConstant(x) === null) {
      const key = keyOf(x), had = env.ints.get(key);
      if (had) return had;
      const at = whole(number(x));
      env.ints.set(key, [ reuse(scope, at[0]), at[1] ]);
      return env.ints.get(key);
    }
    if (x.type !== 'BinaryExpression' || ![ '+', '-', '*' ].includes(x.operator)) return null;
    // (what no 63 bits hold is worked out as a double)
    const l = indexOf(x.left) ?? wholeOf(number(x.left)), r = l && (indexOf(x.right) ?? wholeOf(number(x.right))), most = r && (x.operator === '*' ? l[1] * r[1] : l[1] + r[1]);
    return r && most < 2 ** 63 ? [ Bin(x.operator, T.u64, l[0], r[0]), most ] : null;
  };
  const keyOf = x => {
    switch (x.type) {
      case 'Literal': return String(x.value);
      case 'Identifier': return runConstant(x) !== null ? x.name : constNumber(x) !== null ? String(constNumber(x)) : own(x) ? `${x.name}@${verOf(x.name)}` : `f${valueFor('v ' + x.name, () => coerceValue(readVar(x), T.jsval)).id}`;
      case 'BinaryExpression': return `(${keyOf(x.left)}${x.operator}${keyOf(x.right)})`;
      case 'UnaryExpression': return `${x.operator}${keyOf(x.argument)}`;
      case 'MemberExpression': return x.computed || isField(x) && x.property.name !== 'length' ? `k${load(x).id}` : `new${++ids}`;
    }
    return `new${++ids}`;
  };

  // ---- numbers read or stored: each in a local of its own, as the C compiler can't tell that a store leaves the others
  const keep = (f, key, isFieldOf, kind, x) => {
    const t = nType(x) === T.i32 || nType(x) === T.u32 ? nType(x) : T.f64, l = tmp(scope, t, x), k = { id: ++ids, l: numValue(l), raw: l, key, field: isFieldOf, kind };
    env.kept.set(`${f.id} ${key}`, k);
    return k;
  };
  const stored = (key, isFieldOf, kind) => {
    if (isFieldOf) for (const k of env.vals.keys()) if (k.endsWith('.' + key)) env.vals.delete(k);
    for (const [ k, x ] of env.kept) if (x.field === isFieldOf && (isFieldOf ? x.key === key : (x.kind === TYPES.array) === (kind === TYPES.array) && (kind !== TYPES.array || x.key === key || isNaN(x.key) || isNaN(key)))) env.kept.delete(k);
    // (an object may have been there)
    if (!isFieldOf && kind === TYPES.array) for (const k of env.vals.keys()) if (k.includes('[')) env.vals.delete(k);
  };
  const load = x => {
    if (!x.computed) {
      const f = value(x.object), { name } = x.property, had = env.kept.get(`${f.id} ${name}`);
      if (had) return had;
      return keep(f, name, true, null, field(f, name, TYPES.number).load('f64', 4));
    }
    const e = element(x, false), had = env.kept.get(`${e.f.id} ${e.key}`);
    if (had) return had;
    if (e.kind === TYPES.array) { const k = keep(e.f, e.key, false, e.kind, Call('porf_num_at', [ e.base, e.i ], T.f64)); group.pend.push(k.raw); return k; }
    const v = Load(viewed(typedArrayElements[e.kind][0]), ...address(e));
    return keep(e.f, e.key, false, e.kind, e.kind === TYPES.uint32array ? Convert(T.u32, v, 0) : v);
  };
  const isLength = x => x.type === 'MemberExpression' && !x.computed && !x.optional && x.property.name === 'length';
  const isList = x => { const t = getNodeType(scope, x) ?? kindOfList(x, owner); return t != null ? isRunList(t) : way.asLists.has(pathText(x)); };
  const save = (x, v) => {
    if (!x.computed) {
      if (!isField(x) || x.property.name === 'length') unfit('field');
      if (scope.constr && x.object.type === 'ThisExpression') unfit('a constructor adds');
      const f = value(x.object), { name } = x.property, at = field(f, name, TYPES.number, true);
      v = reuse(scope, v);
      sure();
      back(at.store('f64', 4, tmp(scope, T.f64, at.load('f64', 4))));
      stored(name, true, null);
      keep(f, name, true, null, v);
      stmt(scope, storing(at.store('f64', 4, v), name));
      return;
    }
    const e = element(x, true), isArray = e.kind === TYPES.array;
    v = reuse(scope, v);
    sure();
    if (isArray) back(Store('i64', Bin('+', T.u64, Convert(T.u64, e.base, 0), Bin('<<', T.u64, Convert(T.u64, e.i, 0), Const(T.i32, 3))), 0, tmp(scope, T.i64, Load('i64', Bin('+', T.u64, Convert(T.u64, e.base, 0), Bin('<<', T.u64, Convert(T.u64, e.i, 0), Const(T.i32, 3))), 0))));
      else { const [ ctype ] = typedArrayElements[e.kind], w = Load(viewed(ctype), ...address(e)); back(Store(viewed(ctype), ...address(e), tmp(scope, nType(w), w))); }
    stored(e.key, false, e.kind);
    if (isArray || e.kind === TYPES.float64array) keep(e.f, e.key, false, e.kind, v);
    if (isArray) return stmt(scope, Call('porf_num_put', [ e.base, e.i, v ], T.none));
    const [ ctype ] = typedArrayElements[e.kind];
    stmt(scope, Store(viewed(ctype), ...address(e), ctype === 'f32' || ctype === 'f64' ? v : toUint32(scope, v)));
  };
  // something is stored: how to put it back while this statement is not over
  const back = x => { group.undo.push(x); group.done = true; };
  const names = new Set(), storing = (x, name) => { names.add(name); return markStores(x, [ JvPtr(makeString(scope, name)) ]); };

  // ---- expressions
  const mathOf = (x, args) => runMath(x) in RUN_MATH ? Un(runMath(x), T.f64, args[0]) : RUN_MANY.has(runMath(x)) ? args.reduce((a, b) => Call('porf_math_' + runMath(x), [ a, b ], T.f64)) : Call('porf_math_' + runMath(x), args, T.f64);
  const arithmetic = (op, l, r) => {
    if (op === '+') return Bin('+', T.f64, l, r);
    // (as V8 has it)
    if (op === '**' && nKind(r) === K.Const && r[N_A] === 2) { const v = reuse(scope, l); return Bin('*', T.f64, v, v); }
    return numericOp(scope, op, l, r);
  };
  const isRaw = x => isRawNum(x) || nKind(x) === K.Const || nKind(x) === K.Box && nKind(x[N_B]) === K.Const && x[N_B][N_A] === TYPES.number;
  const number = x => {
    switch (x.type) {
      case 'Literal': return typeof x.value === 'number' ? Const(T.f64, x.value) : unfit('literal');
      case 'Identifier': {
        if (runConstant(x) !== null) return Const(T.f64, runConstant(x));
        const c = constNumber(x);
        if (c !== null) return Const(T.f64, c);
        const t = getNodeType(scope, x);
        if (t != null && t !== TYPES.number) unfit(x.name + ' is no number');
        if (own(x)) {
          const v = readVar(x);
          if (isRaw(v)) return numValue(v);
          if (env.nums.get(x.name) !== 'number') {
            if (env.nums.get(x.name) === 'boolean') unfit(x.name + ' is no number here');
            ask(JvIsNum(v));
            env.nums.set(x.name, 'number');
          }
          return JvNum(v);
        }
        const v = readVar(x);
        if (isRaw(v)) return numValue(nKind(v) === K.Global ? tmp(scope, nType(v), v) : v);
        const f = valueFor('v ' + x.name, () => coerceValue(v, T.jsval));
        if (!factsOf(f).number) { ask(JvIsNum(f.o)); know(f, { number: true }); }
        return JvNum(f.o);
      }
      case 'MemberExpression':
        if (isLength(x)) { if (!isList(x.object)) unfit('length'); const f = value(x.object); return Convert(T.f64, list(f, x.object).len, 0); }
        if (!x.computed && !isField(x)) unfit('field');
        return load(x).l;
      case 'UnaryExpression': return x.operator === '-' ? Un('neg', T.f64, number(x.argument)) : x.operator === '~' ? bitwiseOp(scope, '^', number(x.argument), Const(T.f64, -1)) : x.operator === '+' ? number(x.argument) : unfit(x.operator);
      case 'BinaryExpression': {
        if (!NUMBER_OPERATORS.has(x.operator) || RUN_COMPARE.has(x.operator) || isText(x)) unfit(x.operator);
        const l = number(x.left);
        return arithmetic(x.operator, l, number(x.right));
      }
      case 'ConditionalExpression': return choose(truth(x.test), T.f64, () => number(x.consequent), () => number(x.alternate));
      case 'LogicalExpression': { if (x.operator === '??') unfit('??'); const l = reuse(scope, number(x.left)); return x.operator === '||' ? choose(isTrue(l), T.f64, () => l, () => number(x.right)) : choose(isTrue(l), T.f64, () => number(x.right), () => l); }
      case 'CallExpression': if (x.arguments.length === (RUN_MATH[runMath(x)] ?? RUN_LIBM[runMath(x)]) || RUN_MANY.has(runMath(x)) && x.arguments.length > 1) return mathOf(x, x.arguments.map(number));
    }
    return unfit('number ' + x.type);
  };
  const isTrue = x => { const d = reuse(scope, x); return Bin('||', T.i32, Bin('<', T.i32, d, Const(T.f64, 0)), Bin('>', T.i32, d, Const(T.f64, 0))); };
  // one part of a statement: its own block, for what it asks
  const aside = f => {
    const before = env, was = here, g = group;
    env = copy(env);
    here = Symbol();
    group = { ...g, undo: [ ...g.undo ], saved: new Set(g.saved), pend: [] };
    let x;
    const code = collect(scope, () => { x = f(); sure(); });
    const end = env;
    env = before;
    here = was;
    group = g;
    return [ code, x, end ];
  };
  // either of two, where both may have to ask first
  const choose = (test, type, yes, no) => {
    sure();
    const c = reuse(scope, test), [ a, x ] = aside(yes), [ b, y ] = aside(no);
    if (a.length === 0 && b.length === 0) return Select(c, x, y);
    const v = tmp(scope, type);
    stmt(scope, If(c, [ ...a, Assign(v, x) ], [ ...b, Assign(v, y) ]));
    return v;
  };
  const isNone = (v, x) => {
    const isNull = Bin('&&', T.i32, Bin('==', T.i32, JvType(v), Const(T.i32, TYPES.object)), Bin('==', T.f64, JvNum(v), Const(T.f64, 0))), isUndefined = Bin('==', T.i32, JvType(v), Const(T.i32, TYPES.undefined));
    const nothing = isNothing(x.right) ? x.right : x.left, none = x.operator.length === 2 ? Bin('||', T.i32, isNull, isUndefined) : nothing.type === 'Literal' ? isNull : isUndefined;
    return x.operator[0] === '!' ? Un('!', T.i32, none) : none;
  };
  const truth = x => {
    switch (x.type) {
      case 'Literal': if (typeof x.value === 'boolean') return Const(T.i32, x.value ? 1 : 0); break;
      case 'UnaryExpression': if (x.operator === '!') return Un('!', T.i32, truth(x.argument)); break;
      case 'LogicalExpression': {
        if (x.operator === '??') unfit('??');
        const l = truth(x.left);
        sure();
        const [ code, r ] = aside(() => truth(x.right));
        if (code.length === 0) return Bin(x.operator, T.i32, l, r);
        const c = tmp(scope, T.i32, l);
        stmt(scope, If(x.operator === '&&' ? c : Un('!', T.i32, c), [ ...code, Assign(c, r) ], null));
        return c;
      }
      case 'BinaryExpression': {
        if (!RUN_COMPARE.has(x.operator)) break;
        const equal = RUN_EQUAL.has(x.operator);
        if (equal && (isNothing(x.left) || isNothing(x.right))) {
          const of = isNothing(x.right) ? x.left : x.right;
          if (isNumeric(of) && (of.type !== 'Identifier' || env.nums.get(of.name) === 'number')) { number(of); return Const(T.i32, x.operator[0] === '!' ? 1 : 0); }
          return isNone(any(of), x);
        }
        if (equal && !isNumeric(x.left) && !isNumeric(x.right)) {
          if (x.operator.length === 2) unfit('==');
          const same = sameValue(any(x.left), any(x.right));
          return x.operator === '===' ? same : Un('!', T.i32, same);
        }
        // (a variable that is an index already is known as an integer)
        const known = (y, d) => { const int = exactInt(d), had = !int && y.type === 'Identifier' && env.ints.get(keyOf(y)); return had && had[1] <= 2 ** 52 ? [ Convert(T.i64, had[0], 0) ] : int; };
        const l = number(x.left), r = number(x.right), li = known(x.left, l), ri = li && known(x.right, r);
        return Bin(x.operator.startsWith('==') ? '==' : x.operator.startsWith('!=') ? '!=' : x.operator, T.i32, ri ? li[0] : l, ri ? ri[0] : r);
      }
      case 'Identifier': {
        if (isNothing(x)) return Const(T.i32, 0);
        if (isNumeric(x)) break;
        const v = readVar(x);
        if (x._taken && nType(v) === T.i32) return v;
        if (own(x) && env.nums.get(x.name) === 'boolean') return Bin('!=', T.f64, JvNum(v), Const(T.f64, 0));
        return truthy(scope, once(v), getNodeType(scope, x));
      }
      case 'MemberExpression': {
        if (x.computed || isLength(x)) break;
        if (!isField(x)) unfit('field');
        const f = value(x.object), at = field(f, x.property.name, 0);
        return JvTruthy(tmp(scope, T.jsval, Box(at.load('f64', 4), at.load('u8', 6))));
      }
    }
    return isTrue(number(x));
  };
  const once = x => nKind(x) === K.Global ? tmp(scope, nType(x), x) : reuse(scope, x);
  // === of two values of which neither is known to be a number
  const sameValue = (a, b) => condOf(scope, { type: 'BinaryExpression', operator: '===', left: identNode(tmp(scope, T.jsval, a)[N_A]), right: identNode(tmp(scope, T.jsval, b)[N_A]) });
  // whatever it is
  const any = x => {
    if (isNumeric(x)) return valNumber(number(x));
    if (isFlag(x)) return Box(Convert(T.f64, truth(x), CONVERT_SIGNED), Const(T.i32, TYPES.boolean));
    switch (x.type) {
      case 'Literal': if (x.regex || x.bigint) unfit('literal'); return coerceValue(generate(scope, x), T.jsval);
      case 'Identifier': if (isNothing(x)) return valUndefined(); return own(x) ? coerceValue(readVar(x), T.jsval) : value(x).o;
      case 'MemberExpression': if (x.computed) {
        const e = element(x, false);
        if (e.kind !== TYPES.array) return valNumber(load(x).l);
        const had = env.vals.get(`${e.f.id}[${e.key}`);
        if (had) return had.o;
        const v = tmp(scope, T.jsval, Call('porf_any_at', [ e.base, e.i ]));
        ask(Bin('!=', T.i32, JvType(v), Const(T.i32, TYPES.undefined)));
        return v;
      } // falls through
      case 'ThisExpression': return value(x).o;
      case 'ConditionalExpression': return choose(truth(x.test), T.jsval, () => any(x.consequent), () => any(x.alternate));
      case 'LogicalExpression': {
        const l = tmp(scope, T.jsval, any(x.left));
        if (x.operator === '??') return choose(isNone(l, { operator: '==', left: x.left, right: { type: 'Identifier', name: 'undefined' } }), T.jsval, () => any(x.right), () => l);
        return x.operator === '||' ? choose(JvTruthy(l), T.jsval, () => l, () => any(x.right)) : choose(JvTruthy(l), T.jsval, () => any(x.right), () => l);
      }
    }
    return unfit('any ' + x.type);
  };
  const given1 = (x, declared, by) => {
    const kind = kindOfVar(x);
    if (kind === 'number') { const v = once(number(by)); return put(x, declared, kind, v, null, intOf(x, by)); }
    if (kind === 'boolean' && isFlag(by)) return put(x, declared, kind, truth(by));
    const f = [ 'Identifier', 'ThisExpression', 'MemberExpression' ].includes(by.type) && !(by.type === 'MemberExpression' && by.computed && ((uses.get(x.name) ?? 0) & NEVER) === 0) && !isNothing(by) && !isNumeric(by) && !(by.type === 'Identifier' && kindOfVar(by) === 'boolean') ? value(by) : null;
    put(x, declared, 'any', f ? f.o : any(by), f);
  };

  // ---- statements
  // true: what follows is not reached
  const part = x => {
    switch (x.type) {
      case 'EmptyStatement': return false;
      case 'TakenHeld': ask(Bin('==', T.i32, JvType(value(x.callee).o), Const(T.i32, TYPES.function))); return false;
      case 'TakenMethod': askMethod(value(x.object), x.name, x._func); return false;
      case 'VariableDeclaration':
        if (x.kind === 'using') unfit('using');
        for (const { id, init, id: { typeAnnotation } } of x.declarations) {
          if (typeAnnotation) unfit('annotated');
          if (id.type === 'ObjectPattern') {
            const f = value(init);
            for (const { type, computed, key, value: to } of id.properties) {
              if (type !== 'Property' || computed || key.type !== 'Identifier' || to.type !== 'Identifier' || !isField({ property: key }) || key.name === 'length') unfit('pattern');
              const from = { type: 'MemberExpression', object: init, property: key, computed: false };
              given1(to, x.kind !== 'var', from);
            }
          } else if (id.type !== 'Identifier') unfit('pattern');
            else if (init) given1(id, x.kind !== 'var', init);
            else if (x.kind === 'let') { if (!id._taken) { if (!own(id, true) || nType(slotOf(id)) !== T.jsval) unfit('let'); assign(scope, slotOf(id), valUndefined()); env.nums.delete(id.name); env.vals.delete('v ' + id.name); env.vers.set(id.name, ++ids); } }
        }
        return false;
      case 'BlockStatement': { for (const y of x.body) if (part(y)) return true; return false; }
      case 'IfStatement': return either(truth(x.test), () => part(x.consequent), x.alternate ? () => part(x.alternate) : null);
      case 'ExpressionStatement': effect(x.expression); return false;
      case 'ReturnStatement': {
        let node = x.argument;
        if (node && node.type !== 'Literal' && !isNothing(node)) {
          const kind = isNumeric(node) || node.type === 'MemberExpression' && node.computed ? 'number' : isFlag(node) ? 'boolean' : 'any', v = local(scope, kind === 'number' ? '#r_return' : '#r_' + kind, kind === 'number' ? T.f64 : T.jsval);
          const got = kind === 'number' ? number(node) : any(node);
          sure();
          if (kind !== 'any') (scope.locals[v[N_A]].metadata ??= {}).type = kind === 'number' ? TYPES.number : TYPES.boolean;
          assign(scope, v, got);
          node = identNode(v[N_A]);
        }
        sure();
        finished();
        generateReturn(scope, { type: 'ReturnStatement', argument: node });
        return true;
      }
      case 'BreakStatement': case 'ContinueStatement': {
        sure();
        const l = loops.at(-1);
        if (!l) { finished(); genStmt(scope, x); return true; }
        if (x.type === 'BreakStatement' && loops.length === 1 && !single) finished();
        stmt(scope, Break(x.type === 'BreakStatement' ? l.brk : l.next));
        return true;
      }
    }
    return unfit(x.type);
  };
  const effect = e => {
    switch (e.type) {
      case 'SequenceExpression': e.expressions.forEach(effect); return;
      case 'LogicalExpression': if (e.operator === '??') unfit('??'); either(e.operator === '&&' ? truth(e.left) : Un('!', T.i32, truth(e.left)), () => effect(e.right), null); return;
      case 'ConditionalExpression': either(truth(e.test), () => effect(e.consequent), () => effect(e.alternate)); return;
      case 'UpdateExpression': {
        const v = Bin(e.operator[0], T.f64, number(e.argument), Const(T.f64, 1));
        if (e.argument.type === 'Identifier') put(e.argument, false, 'number', v, null, intOf(e.argument, { type: 'BinaryExpression', operator: e.operator[0], left: e.argument, right: { type: 'Literal', value: 1 } }));
          else save(e.argument, v);
        return;
      }
      case 'AssignmentExpression': {
        const op = e.operator.slice(0, -1), { left, right } = e;
        if (op !== '' && !NUMBER_OPERATORS.has(op)) unfit(e.operator);
        if (left.type === 'Identifier') return op === '' ? given1(left, false, right) : put(left, false, 'number', arithmetic(op, number(left), number(right)), null, intOf(left, { type: 'BinaryExpression', operator: op, left, right }));
        if (left.type !== 'MemberExpression') unfit('pattern');
        if (op === '' && isFlag(right) && !left.computed) {
          if (!isField(left)) unfit('field');
          const v = truth(right), f = value(left.object), { name } = left.property, at = field(f, name, TYPES.boolean, true);
          sure();
          back(at.store('f64', 4, tmp(scope, T.f64, at.load('f64', 4))));
          for (const k of env.vals.keys()) if (k.endsWith('.' + name)) env.vals.delete(k);
          stmt(scope, storing(at.store('f64', 4, Convert(T.f64, v, CONVERT_SIGNED)), name));
          return;
        }
        if (storesAny(e)) return saveAny(left, right);
        // (what is read before it is stored is known first)
        return save(left, op === '' ? number(right) : (r => arithmetic(op, number(left), r))(number(right)));
      }
    }
    unfit('effect ' + e.type);
  };
  // whether something other than a number or a boolean is stored: never known for a field read elsewhere (o.x = p.x), which is
  // taken for a number unless things are taken from fields of that name
  const storesAny = ({ operator, left, right }) => operator === '=' && !isNumeric(right) && !isFlag(right) && !(right.type === 'MemberExpression' && !right.computed && !left.computed && !way.placeFields.has(left.property.name));
  const saveAny = (x, by) => {
    const f = [ 'Identifier', 'ThisExpression' ].includes(by.type) && !isNothing(by) || by.type === 'MemberExpression' && !by.computed ? value(by) : null, v = f ? f.o : once(any(by));
    if (!x.computed) {
      if (!isField(x) || x.property.name === 'length') unfit('field');
      if (scope.constr && x.object.type === 'ThisExpression') unfit('a constructor adds');
      const o = value(x.object), { name } = x.property, at = field(o, name, 0, true);
      sure();
      back(at.store('u8', 6, tmp(scope, T.i32, at.load('u8', 6))));
      back(at.store('f64', 4, tmp(scope, T.f64, at.load('f64', 4))));
      stored(name, true, null);
      untyped(name);
      stmt(scope, at.store('f64', 4, JvNum(v)));
      stmt(scope, storing(at.store('u8', 6, JvType(v)), name));
      stmt(scope, Call('porf_any_stored', [ factsOf(o).ptr, v ], T.none));
      if (f) env.vals.set(`${o.id}.${name}`, f);
      return;
    }
    const e = element(x, true);
    if (e.kind !== TYPES.array) unfit('a number is stored there');
    sure();
    const at = Bin('+', T.u64, Convert(T.u64, e.base, 0), Bin('<<', T.u64, Convert(T.u64, e.i, 0), Const(T.i32, 3)));
    back(Store('i64', at, 0, tmp(scope, T.i64, Load('i64', at, 0))));
    stored(e.key, false, e.kind);
    stmt(scope, Call('porf_any_put', [ JvPtr(e.f.o), e.base, e.i, v ], T.none));
    if (f) env.vals.set(`${e.f.id}[${e.key}`, f);
  };
  const either = (test, yes, no) => {
    sure();
    const before = env, ends = [], was = here;
    let left = true, stuck = false;
    const way1 = f => collect(scope, () => {
      const g = group;
      env = copy(before);
      here = Symbol();
      group = { ...g, undo: [ ...g.undo ], saved: new Set(g.saved), pend: [] };
      const l = f();
      if (!l) { sure(); left = false; ends.push(env); }
      // (it can't be put back after them)
      if (group.to !== g.to || group.done || group.undo.length > g.undo.length) stuck = true;
      group = g;
    });
    const a = way1(yes), b = no ? way1(no) : null;
    if (!no) { left = false; ends.push(before); }
    stmt(scope, If(test, a, b));
    env = meet(before, ends);
    group.done = true;
    group.stuck ||= stuck;
    // (what follows one that leaves is not always reached)
    here = left || ends.length < (no ? 2 : 1) + (no ? 0 : 1) ? Symbol() : was;
    return left;
  };

  // ---- what a loop does to what is known before it
  const effectsOf = node => {
    const cached = way.effects;
    if (cached.has(node)) return cached.get(node);
    const e = { names: new Set(), opaque: false, fields: new Set(), places: new Set(), lists: false };
    const simple = list => find(list, x => {
      const to = x.type === 'AssignmentExpression' ? x.left : x.type === 'UpdateExpression' ? x.argument : null;
      if (to?.type === 'Identifier') e.names.add(to.name);
      if (to?.type === 'MemberExpression') if (to.computed) e.lists = true; else { e.fields.add(to.property.name); if (storesAny(x)) e.places.add(to.property.name); }
      if (x.type === 'VariableDeclarator') find(x.id, y => { if (y.type === 'Identifier') e.names.add(y.name); });
      return false;
    });
    const go = x => {
      if (!x) return;
      if (isOpaque(x)) { e.opaque = true; simple(x); return; }
      switch (x.type) {
        case 'BlockStatement': x.body.forEach(go); return;
        case 'IfStatement': simple(testOf(x)); go(x.consequent); go(x.alternate); return;
        case 'SwitchStatement': go(cased(x)); return;
        case 'ForStatement': case 'WhileStatement': case 'DoWhileStatement': case 'ForOfStatement': if (x.init) go(initOf(x)); simple(bindOf(x)); simple(testOf(x)); simple(updateOf(x)); go(x.body); return;
        default: simple(stepsOf(x));
      }
    };
    simple(bindOf(node));
    simple(testOf(node));
    simple(updateOf(node));
    go(node.body);
    cached.set(node, e);
    return e;
  };
  const initOf = node => node.init.type === 'VariableDeclaration' ? node.init : (way.inits ??= new Map()).get(node) ?? way.inits.set(node, { type: 'ExpressionStatement', expression: node.init }).get(node);
  const intoLoop = node => {
    const e = effectsOf(node);
    if (e.opaque) forget(); else {
      for (const x of e.fields) stored(x, true, null);
      if (e.lists) { env.kept = new Map([ ...env.kept ].filter(([ , x ]) => x.field)); for (const k of env.vals.keys()) if (k.includes('[')) env.vals.delete(k); }
      for (const name of e.places) untyped(name);
    }
    for (const name of e.names) {
      env.vers.set(name, ++ids);
      env.vals.delete('v ' + name);
      if (env.nums.get(name) !== 'number' || (uses.get(name) & NEVER) !== 0 || !isNumeric({ type: 'Identifier', name, _taken: name[0] === '#' }) || e.opaque) env.nums.delete(name);
    }
    return e;
  };
  // anything may have happened to objects, lists and other functions' variables
  const forget = () => {
    env.facts = lasting(env.facts);
    env.within = new Set();
    env.kept = new Map();
    env.epoch = ++ids;
    for (const k of env.vals.keys()) if (k !== 'this' && !steady.has(k) && !(k.startsWith('v ') && scope.locals[k.slice(2)] && !scope.closureOwnLocals?.[k.slice(2)] && !scope.closureCaptures?.[k.slice(2)])) env.vals.delete(k);
  };
  const opaque = node => {
    if (find(node, x => /^(Function|ArrowFunction|Class)|^Yield|^Await/.test(x.type)).length > 0) { sure(); leave(); return true; }
    sure();
    stats.opaque += 1;
    const { way: w } = scope;
    scope.way = null;
    inferLoopStart(scope);
    try { genStmt(scope, node); } finally { inferLoopEnd(scope); scope.way = w; }
    forget();
    find(node, x => {
      const to = x.type === 'AssignmentExpression' ? x.left : x.type === 'UpdateExpression' ? x.argument : x.type === 'VariableDeclarator' ? x.id : null;
      if (to) find(to, y => { if (y.type === 'Identifier') { env.nums.delete(y.name); env.vals.delete('v ' + y.name); env.vers.set(y.name, ++ids); } });
      return false;
    });
    // (nothing goes back past it)
    group.done = group.stuck = true;
    return runLeaves(node);
  };
  const statement = node => {
    asking = node.type + '@' + node.start;
    if (isOpaque(node)) { if (marks.has(node)) anew(marks.get(node)); return opaque(node); }
    try {
      if (node.type !== 'BlockStatement') begin(marks.get(node));
      if (node.type === 'SwitchStatement') node = cased(node);
      switch (node.type) {
        case 'BlockStatement': return block(node.body);
        case 'IfStatement': {
          if (soon) { const [ list, i ] = soon; soon = null; askSoon(list, i); }
          const [ steps, test ] = testOf(node);
          steps.forEach(part);
          // (what the first of several tests has asked holds for the statements too)
          const list = node.alternate || steps.length > 0 ? [ test ] : conjuncts(test);
          const nest = k => k === list.length ? () => statement(node.consequent) : () => either(truth(list[k]), nest(k + 1), null);
          return node.alternate ? either(truth(test), () => statement(node.consequent), () => statement(node.alternate)) : nest(0)();
        }
        case 'ForStatement': case 'WhileStatement': case 'DoWhileStatement': case 'ForOfStatement': return loop(node);
        default: { let left = false; for (const x of stepsOf(node)) left = part(x) || left; return left; }
      }
    } catch (e) {
      if (e instanceof Unfit && e.at === undefined) e.at = node;
      throw e;
    }
  };
  // (soon: the statements around the next one)
  let soon = null;
  const block = list => {
    for (let i = 0; i < list.length; i++) {
      soon = (list[i].type === 'IfStatement' || list[i].type === 'SwitchStatement') && i < list.length - 1 && !process.env.PORF_NO_SOON ? [ list, i ] : null;
      if (statement(list[i])) return true;
    }
    return false;
  };
  const LEAVES = [ 'ReturnStatement', 'BreakStatement', 'ContinueStatement' ];
  // objects and lists that statements after a branch use in any case are opened before it
  const askSoon = (around, from) => {
    const all = [], within = [];
    for (let i = from; i < around.length; i++) {
      const x = around[i].type === 'SwitchStatement' ? cased(around[i]) : around[i];
      if (isOpaque(around[i]) || WAY_LOOPS.has(x.type)) break;
      if (x.type === 'IfStatement') { if (find(x, y => LEAVES.includes(y.type)).length > 0) break; } else if (x.type !== 'BlockStatement') within.push(stepsOf(x));
      all.push(x);
    }
    if (within.length === 0) return;
    const e = effectsOf({ body: { type: 'BlockStatement', body: all } }), attempt = f => { try { f(); } catch (err) { if (!(err instanceof Unfit)) throw err; } };
    if (e.opaque) return;
    for (const [ x ] of wantedIn(within, e)[0]) attempt(() => {
      if (!pathsIn(around[from]).has(pathText(x.object))) return;
      const f = value(x.object);
      if (x.computed || isLength(x)) { if (isList(x.object)) list(f, x.object); } else if (factsOf(f).kind === undefined && !factsOf(f).asked) openTable(f);
    });
  };
  const paths = new Map(), pathsIn = node => { if (!paths.has(node)) paths.set(node, new Set(find(node, x => x.type === 'MemberExpression').map(x => pathText(x.object)))); return paths.get(node); };
  const loop = node => {
    const at = way.loops.get(node.body);
    if (!at) unfit('a loop without marks');
    if (node.init) { const x = initOf(node); try { for (const y of stepsOf(x)) part(y); } catch (e) { if (e instanceof Unfit) e.at = node; throw e; } }
    if (node.type === 'ForOfStatement') {
      const f = value(node.right), { kind, len } = list(f, node.right), { r, i } = ofOf(node);
      if (kind !== TYPES.array) unfit('of numbers');
      if (ownIteration()) ask(Bin('==', T.i32, Bin('&', T.i32, Load('i32', JvPtr(f.o), 12), Const(T.i32, -8)), Const(T.i32, 0)));
      sure();
      for (const [ l, x ] of [ [ at.root, f.o ], [ at.counter, Const(T.i32, 0) ], [ at.pointer, JvPtr(f.o) ], [ at.length, len ], ...at.rec ? [ [ at.rec, valUndefined() ], [ Local(at.pend, T.i32), Const(T.i32, 0) ] ] : [] ]) assign(scope, l, coerceValue(x, nType(l)));
      env.vals.set('v ' + r.name, f);
      env.vers.set(i.name, ++ids);
    }
    anew(at.head);
    loopBody(node, at, fresh(scope));
    group = { ...group, done: true };
    return false;
  };
  const single = type === 'once';
  const finished = () => stmt(scope, single ? Store('u32', tries, 0, Bin('+', T.u32, left, Bin('<', T.i32, left, u32(ONCE_TRIES)))) : If(Bin('!=', T.i32, left, u32(WAY_TRIES)), [ Store('u32', tries, 0, u32(WAY_TRIES)) ], null));
  const tries = way.tries ??= DataRef(dataSeg(unitOf(scope), null, single ? [ ONCE_TRIES & 255, ONCE_TRIES >> 8, 0, 0, 0, 0, 0, 0 ] : [ WAY_TRIES, 0, 0, 0, 0, 0, 0, 0 ]));
  // (they live through ordinary statements)
  const turns = local(scope, '#turns' + out, T.u32), left = local(scope, '#left' + out, T.u32);
  // turn: done at the start of each turn of the outermost
  const loopBody = (node, at, brk, turn = null) => {
    const e = intoLoop(node), isDo = node.type === 'DoWhileStatement', next = fresh(scope), d = { type: 'for', brk, cont: next, contViaBreak: true }, was = here;
    if (!e.opaque) ahead(node, e);
    sure();
    const head = copy(env), [ steps, test ] = testOf(node), heads = [];
    loops.push({ brk, next, places: e.places });
    depth.push(d);
    here = Symbol();
    for (const f of env.facts.values()) if (f.asked?.ahead === node) f.asked.block = here;
    const code = collect(scope, () => {
      anew(isDo ? marks.get(node.body) ?? at.head : at.head);
      const tested = () => {
        if (!test) return;
        steps.forEach(part);
        for (const x of steps.length > 0 ? [ test ] : conjuncts(test)) {
          const c = truth(x);
          sure();
          stmt(scope, If(Un('!', T.i32, c), [ ...collect(scope, () => { if (loops.length === 1 && !single) finished(); }), Break(brk) ], null));
        }
      };
      if (!isDo) tested();
      if (node.type === 'ForOfStatement') {
        const { bind, i } = ofOf(node);
        part(bind);
        sure();
        assign(scope, at.counter, Bin('+', T.i32, at.counter, Const(T.i32, 1)));
        env.vers.set(i.name, ++ids);
        // (the next is not taken twice: only a statement of the body can be gone back to)
        group = { to: null, undo: [], saved: new Set(), pend: [], done: true };
      }
      if (turn) turn();
      const inside = collect(scope, () => { statement(node.body); sure(); });
      stmt(scope, BlockStmt(inside, next));
      // (every way through the body ends here)
      env = copy(head);
      for (const name of e.names) env.vers.set(name, ++ids);
      here = Symbol();
      group = null;
      anew(at.next);
      for (const x of updateOf(node)) part(x);
      if (isDo) { if (steps.length > 0 || group.undo.length > 0) unfit('do'); tested(); }
      sure();
    });
    depth.pop();
    loops.pop();
    stmt(scope, Loop(null, null, code, brk === out ? fresh(scope) : brk));
    env = head;
    here = Symbol();
    return e;
  };
  // what is read in any case of what e leaves as it is: [ members, and whether as numbers; variables that index ]
  const wantedIn = (within, e) => {
    const wanted = [], numbers = new Set();
    const steady = x => x.type === 'ThisExpression' || x.type === 'Identifier' && !e.names.has(x.name) && (!x._taken || !!x._slot) || x.type === 'MemberExpression' && isField(x) && !e.fields.has(x.property.name) && x.property.name !== 'length' && steady(x.object);
    // num: it is read as a number there
    const go = (x, num = false) => {
      if (!x || typeof x !== 'object') return;
      if (Array.isArray(x)) { x.forEach(y => go(y)); return; }
      switch (x.type) {
        case 'LogicalExpression': go(x.left); return;
        case 'ConditionalExpression': case 'IfStatement': go(x.test); return;
        case 'BinaryExpression': { const n = NUMBER_OPERATORS.has(x.operator) && !RUN_EQUAL.has(x.operator) && !isText(x); go(x.left, n); go(x.right, n); return; }
        case 'CallExpression': x.arguments.forEach(y => go(y, runMath(x) !== '')); return;
        case 'UnaryExpression': go(x.argument, x.operator === '-' || x.operator === '+' || x.operator === '~'); return;
        case 'UpdateExpression': go(x.argument); return;
        case 'AssignmentExpression': go(x.left, x.operator !== '='); go(x.right, x.operator !== '='); return;
        case 'MemberExpression': go(x.object); if (x.computed) go(x.property, true); if (steady(x.object)) wanted.push([ x, num ]); return;
        // what an index is worked out from
        case 'Identifier': if (num && !x._taken && !e.names.has(x.name) && !isNothing(x)) numbers.add(x); return;
      }
      for (const k in x) if (k[0] !== '_' && typeof x[k] === 'object') go(x[k]);
    };
    go(within);
    return [ wanted, numbers ];
  };
  // what no turn changes and every one needs is asked before the loop
  const ahead = (node, e) => {
    const within = [ ...testOf(node).flat(), ...updateOf(node), ...bindOf(node) ];
    for (let x of bodyOf(node.body)) {
      if (isOpaque(x) || WAY_LOOPS.has(x.type)) break;
      if (x.type === 'SwitchStatement') x = cased(x);
      if (x.type === 'IfStatement') { within.push(testOf(x)); if (find(x, y => [ 'ReturnStatement', 'BreakStatement', 'ContinueStatement' ].includes(y.type)).length > 0) break; continue; }
      within.push(stepsOf(x));
    }
    const [ wanted, numbers ] = wantedIn(within, e), attempt = f => { try { f(); } catch (err) { if (!(err instanceof Unfit)) throw err; } };
    for (const x of numbers) if (kindOfVar(x) === 'number') attempt(() => way.indexNames.has(x.name) ? indexOf(x) : number(x));
    for (const [ x, num ] of wanted) attempt(() => {
      const f = value(x.object);
      if (isLength(x)) { if (isList(x.object)) list(f, x.object); return; }
      if (x.computed) {
        list(f, x.object);
        if (x.property.type === 'Literal' && Number.isInteger(x.property.value) && x.property.value >= 0 && x.property.value < 65536) { roomFor(f, x.property.value); if (num && !e.lists) load(x); }
        return;
      }
      if (factsOf(f).kind !== undefined) return;
      if (!factsOf(f).asked) openTable(f);
      if (factsOf(f).asked.block === here) factsOf(f).asked.ahead = node;
        else field(f, x.property.name, num && !e.places.has(x.property.name) ? TYPES.number : 0);
      // (a number that no turn stores)
      if (num && !e.fields.has(x.property.name)) load(x);
    });
    sure();
  };

  // ---- all of it
  way.placeFields = new Set();
  way.asLists = new Set(find(decl, x => x.type === 'MemberExpression' && x.computed).map(x => pathText(x.object)));
  const prepare = x => {
    if (!x) return;
    if (isOpaque(x)) { scan(x); return; }
    switch (x.type) {
      case 'BlockStatement': x.body.forEach(prepare); return;
      case 'IfStatement': scan(testOf(x)); prepare(x.consequent); prepare(x.alternate); return;
      case 'SwitchStatement': prepare(cased(x)); return;
      case 'ForStatement': case 'WhileStatement': case 'DoWhileStatement': case 'ForOfStatement': if (x.init) scan(stepsOf(initOf(x))); scan(bindOf(x)); scan(testOf(x)); scan(updateOf(x)); prepare(x.body); return;
      default: scan(stepsOf(x));
    }
  };
  prepare(decl);
  for (const l of [ decl, ...lists.values(), ...[ ...ofs.values() ].map(x => x?.bind) ]) {
    if (l) find(l, x => { if (x.type === 'MemberExpression') { if (x.object.type === 'MemberExpression' && !x.object.computed) way.placeFields.add(x.object.property.name); if (x.computed) way.asLists.add(pathText(x.object)); } return false; });
  }
  // what indexes are made of
  const sums = x => x.type === 'Identifier' ? [ x.name ] : x.type === 'BinaryExpression' && (x.operator === '+' || x.operator === '-' || x.operator === '*') ? [ ...sums(x.left), ...sums(x.right) ] : [];
  way.indexNames = new Set();
  for (const l of [ decl, ...lists.values() ]) find(l, x => { if (x.type === 'MemberExpression' && x.computed) for (const y of sums(x.property)) way.indexNames.add(y); return false; });
  for (const name of way.indexNames) for (const by of given.get(name) ?? []) for (const y of sums(by)) way.indexNames.add(y);
  const code = collect(scope, single ? () => emitIf(scope, Bin('>=', T.i32, left, u32(ONCE_TRY)), () => {
    // (a try is paid first and given back at the end: nothing to do where it is left)
    stmt(scope, Store('u32', tries, 0, Bin('-', T.u32, left, u32(ONCE_TRY))));
    if (block(decl.body)) return;
    sure();
    finished();
    stmt(scope, Break(out));
  }) : () => {
    // (the turn before was an ordinary one: four that went well make up for it)
    emitIf(scope, Bin('<', T.i32, turns, u32(5)), () => {
      assign(scope, left, Bin('-', T.u32, left, u32(1)));
      stmt(scope, Store('u32', tries, 0, left));
    });
    emitIf(scope, Bin('!=', T.i32, left, u32(0)), () => {
      assign(scope, turns, u32(0));
      const { head, rec } = way.loops.get(decl.body);
      group = { to: head, undo: [], saved: new Set(), pend: [], done: false };
      if (rec) ask(Bin('==', T.i32, JvType(rec), Const(T.i32, TYPES.undefined)));
      // variables that have numbers in every turn: their types are one constant then
      const maybe = [];
      for (const name of effectsOf(decl).names) {
        const x = way.nodes.get(name), init = x?._resolvedVariable?.node?._declarator?.init;
        if (!x || x._taken || !own(x) || x._tdzCheck || !init || !isNumeric(init) || init.start >= decl.start || scope.locals[name]?.type !== T.jsval) continue;
        const l = slotOf(x);
        if (kindOfVar(x) !== 'number') { maybe.push([ name, l ]); continue; }
        ask(JvIsNum(l));
        assign(scope, l, valNumber(JvNum(l)));
        env.nums.set(name, 'number');
      }
      const before = BlockStmt([]), not = collect(scope, leave);
      stmt(scope, before);
      loopBody(decl, way.loops.get(decl.body), out, () => assign(scope, turns, Bin('+', T.u32, turns, u32(1))));
      // (those that were given nothing else, which is known now)
      for (const [ name, l ] of maybe) if (putKinds.get(name) === 'number') before[N_A].push(If(Un('!', T.i32, JvIsNum(l)), not, null), Assign(l, valNumber(JvNum(l))));
    });
  });
  for (const t of tables) {
    const { bytes, entry, fields, asked, places } = t;
    const list = [ ...fields ], isWords = new Map();
    const slots = process.env.PORF_NO_SLOTS ? null : slotsFor(t.of, owner, list.map(([ name ]) => name));
    if (!slots) for (const node of t.others) node.splice(0, node.length, ...Const(T.i32, 0));
    if (slots) for (const { node, name, base, of } of places) {
      const i = slots.get(name), group = i >> 3;
      if (base === null) { node.splice(0, node.length, ...Const(T.i32, 1)); continue; }
      node[N_B] = base;
      node[N_C] = of === 4 ? 8 + i * 8 + group * 8 : i + group * 64;
    }
    for (const { at, out, base, wants } of asked) {
      if (slots && wants.size > 0) {
        // eight types to a word
        const words = new Map(), half = x => Bin('|', T.u64, Bin('<<', T.u64, Const(T.u64, x[1]), Const(T.i32, 32)), Const(T.u64, x[0]));
        for (const [ name, want ] of wants) {
          const i = slots.get(name), group = i >> 3, w = words.get(group) ?? words.set(group, { n: 0, i, want, mask: [ 0, 0 ], is: [ 0, 0 ] }).get(group), h = (i & 7) >> 2, by = 2 ** ((i & 3) * 8);
          w.n++; w.mask[h] += 255 * by; w.is[h] += want * by;
        }
        const each = [ ...words ].map(([ group, { n, i, want, mask, is } ]) => n === 1 ? Bin('==', T.i32, Load('u8', base, i + group * 64), Const(T.i32, want))
          : Bin('==', T.i32, Bin('&', T.u64, Convert(T.u64, Load('i64', base, group * 72), 0), half(mask)), half(is)));
        at[N_A].push(If(Un('!', T.i32, each.reduce((a, b) => Bin('&', T.i32, a, b))), out, null));
        continue;
      }
      const xs = [ ...wants ], unless = x => If(Un('!', T.i32, x), out, null), each = () => unless(xs.map(([ name, want ]) => typeIs(t, name, base, want)).reduce((a, b) => Bin('&', T.i32, a, b)));
      if (xs.length > FEW) {
        for (const [ name, want ] of xs) isWords.set(name, want);
        for (const k of [ 0, 1 ]) at[N_A].push(unless(Call('porf_types_are', [ Load('i64', Bin('+', T.u32, base, Load('u16', entry, 4 + k * 2)), 0), Load('i64', entry, 8 + k * 16), Load('i64', entry, 16 + k * 16) ], T.i32)));
        // (some are in a third word of a large object)
        at[N_A].push(If(Bin('!=', T.i32, Load('u8', entry, 46), Const(T.i32, 0)), [ each() ], null));
      } else if (xs.length > 0) at[N_A].push(each());
    }
    bytes[44] = list.length;
    bytes[45] = 3;
    bytes[47] = slots ? 1 : 0;
    if (slots) bytes.fill(0xff, 8, 16);
    for (const [ name, { write, must } ] of list) {
      const hash = ctHash({ property: { name } });
      bytes.push(hash & 0xff, (hash >> 8) & 0xff, (hash >> 16) & 0xff, (hash >> 24) & 0xff, 0, 0, 0, 0, isWords.get(name) ?? 0, write ? 1 : 0, must || slots ? 0 : 1, slots ? slots.get(name) + 1 : 0);
    }
  }
  way.stats = stats;
  way.stored = [ ...names ];
  if (single) {
    code.push(...collect(scope, () => emitIf(scope, Bin('<', T.i32, left, u32(ONCE_TRY)), () => {
      const off = tmp(scope, T.u32, Bin('+', T.u32, Load('u32', tries, 4), u32(1)));
      stmt(scope, Store('u32', tries, 4, off));
      emitIf(scope, Bin('==', T.i32, Bin('&', T.u32, off, u32(255)), u32(0)), () => stmt(scope, Store('u32', tries, 0, u32(4 * ONCE_TRY))));
    })));
    return [ [ Assign(left, Load('u32', tries, 0)) ], code ];
  }
  // before the loop, before a turn. (with no tries left the turns stay as many, and every 256th gives a few again: a list
  // may only have been growing)
  code.push(...collect(scope, () => emitIf(scope, Bin('==', T.i32, left, u32(0)), () => {
    assign(scope, turns, u32(5));
    const off = tmp(scope, T.u32, Bin('+', T.u32, Load('u32', tries, 4), u32(1)));
    stmt(scope, Store('u32', tries, 4, off));
    emitIf(scope, Bin('==', T.i32, Bin('&', T.u32, off, u32(255)), u32(0)), () => {
      assign(scope, left, u32(4));
      stmt(scope, Store('u32', tries, 0, left));
    });
  })));
  return [ [ Assign(turns, u32(5)), Assign(left, Load('u32', tries, 0)) ], code ];
};
let wayTests = 0, wayCount = 0, wayExits = 0;
const WAY_TRIES = 64;
// (below 2 ** 24, and what is left of it without the largest constant index: both one instruction's constant)
const ROOM_SURE = 0xFFF000;
// a stretch of statements: what a try costs (one that goes through gives one more), how many there are at most
const ONCE_TRY = 16, ONCE_TRIES = 1024;
// whether something is assigned to a name declared nowhere. Generating that makes it a global (sloppy mode), so of code made
// twice the second copy would take it for declared
const makesGlobal = (scope, x) => find(x, y => {
  const to = y.type === 'AssignmentExpression' || /^For(In|Of)/.test(y.type) ? y.left : y.type === 'UpdateExpression' ? y.argument : null;
  return to !== null && !/^(Member|Variable)/.test(to.type) && find(to, z => z.type === 'Identifier' && z._resolvedVariable == null && !z._taken && ifIdentifierErrors(scope, z)).length > 0;
}).length > 0;
const noWays = scope => globalThis.precompile || process.env.PORF_NO_FAST_WAYS || process.env.PORF_NO_NUMBER_RUNS || Prefs.d || !Prefs.ic || pendingLabels.length > 0 || scope.asUsual || scope.way || scope.loopTypes || scope.inEval || scope.generator || scope.async || scope._feedbackPlan || runsOnce(scope);
// (a statement that is never reached has no mark)
const marksIn = (way, ordinary) => {
  const there = new Set(), look = x => { if (Array.isArray(x)) { if (nKind(x) === K.Block) there.add(x); for (const y of x) look(y); } };
  look(ordinary);
  for (const [ node, at ] of way.marks) if (!there.has(at)) way.marks.delete(node);
  for (const [ node, at ] of way.loops) if (!there.has(at.head) || !there.has(at.next)) way.loops.delete(node);
};
const wayWorth = (scope, type, way, fast) => {
  const { stats } = way;
  let worth = fast !== null && stats.uses >= (type === 'once' ? 6 : 4) && stats.uses >= stats.opaque * 3;
  if (worth && process.env.WAYS) { const [ a, b ] = process.env.WAYS.split('-'); if (wayCount < +a || wayCount >= +b) worth = false; wayCount++; }
  if (process.env.WAYLOG) process.stderr.write(`WAY ${worth ? 'yes' : 'no '} ${scope.name} ${type} uses ${stats?.uses} opaque ${stats?.opaque} exits ${stats?.exits} ${way.why ?? ''} ${(way.refusals ?? []).join(' | ')}\n`);
  return worth;
};
// a mark nothing goes to is none
const wayDone = way => { for (const at of [ ...way.marks.values(), ...[ ...way.loops.values() ].flatMap(x => [ x.head, x.next ]) ]) if (!joined.has(at)) at[N_B] = null; };

// how many statements from i on are a stretch: no loops, nothing made that keeps variables (0: not worth a fast way)
const stretchFrom = (scope, list, i) => {
  if (process.env.PORF_NO_STRETCHES || noWays(scope)) return 0;
  let j = i, members = 0;
  for (; j < list.length; j++) {
    const x = list[j];
    if (find(x, y => /^(For|While|DoWhile|Labeled|Try|With)|^(Function|ArrowFunction|Class)|^Yield|^Await/.test(y.type) || y.type === 'VariableDeclaration' && /using/.test(y.kind)).length > 0 || makesGlobal(scope, x)) break;
    // (any function that is a value may be called by new: one that has no this isn't meant to)
    if (scope.constr && find(x, y => y.type === 'ThisExpression').length > 0) return 0;
    members += find(x, y => y.type === 'MemberExpression').length;
    if (runLeaves(x)) { j++; break; }
  }
  return members < 6 ? 0 : j - i;
};
// a stretch made twice: as a loop of one turn, whose fast way ends by leaving out the ordinary one
const genStretch = (scope, list) => {
  const L = fresh(scope), way = scope.way = { marks: new Map(), loops: new Map(), runs: [] }, body = { type: 'BlockStatement', body: list, start: list[0].start, end: list.at(-1).end };
  let ordinary, types;
  scope.cold = !process.env.PORF_NO_COLD;
  inferBranchStart(scope);
  try { ordinary = collect(scope, () => genList(scope, list)); types = scope.inferTree.at(-1); } finally { inferBranchEnd(scope); scope.way = null; scope.cold = false; }
  for (const { list, from, to, usual } of way.runs.reverse()) list.splice(from, to - from, ...usual);
  marksIn(way, ordinary);
  const fast = fastWay(scope, body, 'once', way, L);
  if (!wayWorth(scope, 'once', way, fast)) return false;
  const [ first, code ] = fast;
  markStores(code.at(-2), way.stored.map(name => JvPtr(makeString(scope, name))));
  wayDone(way);
  stmt(scope, BlockStmt([ ...first, ...code, ...ordinary ], L));
  Object.assign(scope.inferTree.at(-1), types);
  return true;
};

// a loop with a fast way, or null
const genWay = (scope, decl, type) => {
  if (type === 'dowhile' || noWays(scope)) return null;
  if (find(decl, x => /^(Function|ArrowFunction|Class)|^Yield|^Await/.test(x.type)).length > 0 || makesGlobal(scope, { ...decl, init: null })) return null;
  if (find(decl.body, x => x.type === 'MemberExpression').length < 4 || type === 'forof' && (decl.await || !decl.body)) return null;
  if (decl.init) genStmt(scope, decl.init);
  const plain = { ...decl, init: null }, L = fresh(scope), way = scope.way = { marks: new Map(), loops: new Map(), runs: [] };
  let ordinary;
  const usual = () => type === 'forof' ? genForOf(scope, plain) : genLoop(scope, plain, type, L);
  // (made small: it is there for what the fast way leaves)
  scope.cold = !process.env.PORF_NO_COLD;
  try { ordinary = collect(scope, usual); } finally { scope.way = null; scope.cold = false; }
  // the ordinary turns have no runs of their own
  for (const { list, from, to, usual } of way.runs.reverse()) list.splice(from, to - from, ...usual);
  marksIn(way, ordinary);
  const fast = way.loops.has(plain.body) ? fastWay(scope, plain, type, way, way.loops.get(plain.body).brk ?? L) : null;
  // (loops inside may have one of their own)
  if (!wayWorth(scope, type, way, fast)) return (type === 'for' ? genFloatLoop(scope, plain) : null) ?? (type === 'forof' ? genForOf(scope, plain) : genLoop(scope, plain, type));
  const [ first, code ] = fast, l = way.loops.get(plain.body).loop ?? ordinary.at(-1);
  markStores(code.at(-2), way.stored.map(name => JvPtr(makeString(scope, name))));
  l[N_C].unshift(...code);
  wayDone(way);
  for (const x of [ ...first, ...ordinary ]) stmt(scope, x);
  return valUndefined();
};

// a loop of numbers, made twice (PORF_NO_NUMBER_LOOPS)
const genNumberLoop = (scope, decl, type) => {
  if (globalThis.precompile || process.env.PORF_NO_NUMBER_RUNS || process.env.PORF_NO_NUMBER_LOOPS || Prefs.d || pendingLabels.length > 0 || scope.asUsual || scope.loopTypes || runsOnce(scope)) return null;
  if (decl.init) genStmt(scope, decl.init);
  const loop = decl.init ? { ...decl, init: null } : decl, plan = numberRun(scope, null, 0, { decl: loop, type });
  if (!plan?.places || plan.places.size === 0 && [ ...plan.vars ].every(([ name, v ]) => v.inner || !v.set || scope.locals[name]?.type !== T.jsval)) return genWay(scope, loop, type) ?? (type === 'for' ? genFloatLoop(scope, loop) : null) ?? genLoop(scope, loop, type);
  genNumberRun(scope, null, plan);
  return valUndefined();
};

// top-level await: synchronously drain promise jobs as there is no coroutine to suspend
const awaitValue = (scope, value) => {
  if (scope.topLevel) return builtinCall(scope, '__Porffor_promise_awaitSync', [ value ]);
  scope.hasAwait = true;
  return Await(builtinCall(scope, '__Porffor_promise_awaitValue', [ value ]));
};

const generateForOf = (scope, decl) => genWay(scope, decl, 'forof') ?? genForOf(scope, decl);
const genForOf = (scope, decl) => {
  // (its fast way has the same)
  const { way } = scope, id = way ? fresh(scope) : '', hold = (what, type, x) => { const l = way ? local(scope, '#of' + what + id, type) : tmp(scope, type); if (x) assign(scope, l, x); return l; };
  const root = hold('r', T.jsval, coerceValue(generate(scope, decl.right), T.jsval));
  const rootKnown = knownType(scope, getNodeType(scope, decl.right));
  const isAwait = decl.await === true;
  // unknown iterables step arrays inline, the rest through their record
  const shared = !isAwait && rootKnown == null && !(globalThis.precompile && /^__(TypedArray_prototype|Porffor_typedArray|Porffor_iterator)_/.test(scope.name));
  let rec = iteratorRecord(scope, root, rootKnown, shared ? [ TYPES.array ] : [ TYPES.array, TYPES.set, TYPES.map, TYPES.string, TYPES.bytestring ], isAwait ? '__Porffor_iterator_getAsync' : '__Porffor_iterator_get', !shared);
  if (way && rec) rec = hold('i', T.jsval, rec);

  if (decl.left.type === 'Identifier' && !isIdentAssignable(scope, decl.left.name))
    return internalThrow(scope, 'ReferenceError', `${decl.left.name} is not defined`);

  const counter = hold('c', T.i32, Const(T.i32, 0));
  const pointer = hold('p', T.u32, JvPtr(root));
  const length = hold('l', T.i32, LenGet(pointer));

  // a set's or map's order: told that it is walked, it takes another when its entries move
  let order = null;
  const setOrMap = [ TYPES.set, TYPES.map ];
  if (setOrMap.includes(rootKnown) || (rootKnown == null && !shared)) {
    order = tmp(scope, T.i32);
    const begin = () => {
      assign(scope, order, Load('i32', pointer, 20));
      emitIf(scope, Bin('==', T.i32, order, Const(T.i32, 0)), () => {
        assign(scope, order, Const(T.i32, 1));
        stmt(scope, Store('i32', pointer, 20, order));
      });
      assign(scope, counter, Load('i32', pointer, 24));
    };
    if (rootKnown != null) begin();
      else emitIf(scope, setOrMap.map(t => Bin('==', T.i32, JvType(root), Const(T.i32, t))).reduce((a, b) => Bin('||', T.i32, a, b)), begin);
  }
  const followOrder = () => emitIf(scope, Bin('!=', T.i32, Load('i32', pointer, 20), order), () => {
    assign(scope, counter, builtinCall(scope, '__Porffor_hashtableWalk', [ root, order, counter ], T.i32));
    assign(scope, order, Load('i32', pointer, 20));
  });

  const L = fresh(scope);
  const d = { type: 'forof', brk: L, cont: L, contViaBreak: false };
  consumePendingLabels(scope, d);
  const fin = rec ? finallyStart(scope) : null;
  const head = way && BlockStmt([], freshRare(scope));
  if (way) way.loops.set(decl.body, { head, next: head, id, root, counter, pointer, length, rec, pend: fin?.pend, brk: L });
  depth.push(d);
  inferLoopStart(scope);

  const taNext = t => () => {
    // length is rechecked each step as a resizable buffer can change it
    emitIf(scope, Bin('>=', T.i32, counter, typedArrayLength(scope, root, '__Porffor_typedArray_validate')), () => stmt(scope, Break(L)));
    const v = reuse(scope, typedArrayLoad(scope, root, counter, t));
    assign(scope, counter, Bin('+', T.i32, counter, Const(T.i32, 1)));
    return v;
  };
  const strNext = (ctype, size, strType) => () => {
    emitIf(scope, Bin('==', T.i32, counter, length), () => stmt(scope, Break(L)));
    if (size === 1) {
      const out = reuse(scope, charString(Load('u8', Bin('+', T.u32, Bin('+', T.u32, JvPtr(root), Const(T.u32, 4)), counter), 0)));
      assign(scope, counter, Bin('+', T.i32, counter, Const(T.i32, 1)));
      return valOf(out, strType);
    }

    const out = reuse(scope, Alloc(Const(T.i32, 8), strType));
    stmt(scope, Store('u32', out, 0, Const(T.u32, 1)));
    const src = reuse(scope, Bin('+', T.u32, Bin('+', T.u32, JvPtr(root), Const(T.u32, 4)), Bin('*', T.u32, counter, Const(T.u32, size))));
    const c = reuse(scope, Load(ctype, src, 0));
    stmt(scope, Store(ctype, out, 4, c));
    assign(scope, counter, Bin('+', T.i32, counter, Const(T.i32, 1)));

    emitIf(scope, Bin('==', T.i32, Bin('&', T.i32, c, Const(T.i32, 0xFC00)), Const(T.i32, 0xD800)), () =>
      emitIf(scope, Bin('<', T.i32, counter, length), () => {
        const d = reuse(scope, Load(ctype, src, 2));
        emitIf(scope, Bin('==', T.i32, Bin('&', T.i32, d, Const(T.i32, 0xFC00)), Const(T.i32, 0xDC00)), () => {
          stmt(scope, Store('u32', out, 0, Const(T.u32, 2)));
          stmt(scope, Store(ctype, out, 6, d));
          assign(scope, counter, Bin('+', T.i32, counter, Const(T.i32, 1)));
        });
      }));
    return valOf(out, strType);
  };
  const skipTombstones = (count, entries) => {
    const sk = fresh(scope);
    stmt(scope, Loop(Bin('<', T.u32, counter, count), null, [
      If(Bin('!=', T.u64, Load('u64', Bin('+', T.u32, entries, Bin('*', T.u32, counter, Const(T.u32, 8))), 0), Const(T.u64, -1)), [ Break(sk) ], null),
      Assign(counter, Bin('+', T.i32, counter, Const(T.i32, 1)))
    ], sk));
  };

  const valName = tmp(scope, T.jsval)[N_A];
  const body = collect(scope, () => {
    if (way) stmt(scope, head);
    const recordStep = () => {
      const v = tmp(scope, T.jsval);
      const step = () => {
        assign(scope, v, builtinCall(scope, '__Porffor_iterator_step', [ rec ]));
        emitIf(scope, iteratorDone(rec), () => stmt(scope, Break(L)));
        if (isAwait) assign(scope, v, awaitValue(scope, v));
      };
      // async iterators' values are not awaited
      if (isAwait) emitIf(scope, Bin('==', T.jsval, ArrGet(JvPtr(rec), Const(T.i32, 3)), valNum(2)), () => {
        assign(scope, v, builtinCall(scope, '__Porffor_iterator_stepAsync', [ rec, awaitValue(scope, builtinCall(scope, '__Porffor_iterator_nextAsync', [ rec ])) ]));
        emitIf(scope, iteratorDone(rec), () => stmt(scope, Break(L)));
      }, step);
        else step();
      return v;
    };
    const cases = [
      [ [ TYPES.array ], () => {
        emitIf(scope, Bin('>=', T.i32, counter, LenGet(pointer)), () => stmt(scope, Break(L)));
        const v = reuse(scope, arrayIndexGet(scope, pointer, counter));
        if (prefetches()) prefetchAhead(scope, v, pointer, Bin('+', T.i32, counter, Const(T.i32, PREFETCH_AHEAD)));
        assign(scope, counter, Bin('+', T.i32, counter, Const(T.i32, 1)));
        return v;
      } ],

      [ TYPES.__porffor_generator, () => {
        const done = reuse(scope, Call('__Porffor_coroutine_resume', [ root, valUndefined(), Const(T.i32, 0) ], T.i32));
        emitIf(scope, done, () => stmt(scope, Break(L)));
        const v = tmp(scope, T.jsval, Call('__Porffor_coroutine_value', [ root ]));
        emitIf(scope, Call('__Porffor_coroutine_raw', [ root ], T.i32), () => assign(scope, v, builtinCall(scope, '__Porffor_Generator_value', [ root ])));
        return v;
      } ],

      [ TYPES.string, strNext('u16', 2, TYPES.string) ],
      [ TYPES.bytestring, strNext('u8', 1, TYPES.bytestring) ],

      // unknown iterables share one typed array step
      ...(sharesTypedArrays(scope, rootKnown) ? [ [ TYPED_ARRAY_TYPES, () => {
        emitIf(scope, Bin('>=', T.i32, counter, typedArrayLength(scope, root, '__Porffor_typedArray_validate')), () => stmt(scope, Break(L)));
        const v = reuse(scope, builtinCall(scope, '__Porffor_typedArray_getIndex', [ root, valNumber(counter) ]));
        assign(scope, counter, Bin('+', T.i32, counter, Const(T.i32, 1)));
        return v;
      } ] ] : TYPED_ARRAY_TYPES.map(t => [ t, taNext(t) ])),

      [ TYPES.set, () => {
        followOrder();
        const count = reuse(scope, Load('u32', length, 0));
        const entries = reuse(scope, Load('u32', length, 4));
        skipTombstones(count, entries);
        emitIf(scope, Bin('>=', T.i32, counter, count), () => stmt(scope, Break(L)));
        const v = reuse(scope, Load('jsval', Bin('+', T.u32, entries, Bin('*', T.u32, counter, Const(T.u32, 8))), 0));
        assign(scope, counter, Bin('+', T.i32, counter, Const(T.i32, 1)));
        return v;
      } ],

      [ TYPES.map, () => {
        followOrder();
        const count = reuse(scope, Load('u32', length, 0));
        const keysEnt = reuse(scope, Load('u32', length, 4));
        const valsEnt = reuse(scope, Load('u32', Load('u32', pointer, 4), 4));
        skipTombstones(count, keysEnt);
        emitIf(scope, Bin('>=', T.i32, counter, count), () => stmt(scope, Break(L)));
        const off = Bin('*', T.u32, counter, Const(T.u32, 8));
        const kName = tmp(scope, T.jsval)[N_A], vName = tmp(scope, T.jsval)[N_A];
        setLocalWithType(scope, kName, false, Load('jsval', Bin('+', T.u32, keysEnt, off), 0));
        setLocalWithType(scope, vName, false, Load('jsval', Bin('+', T.u32, valsEnt, off), 0));
        assign(scope, counter, Bin('+', T.i32, counter, Const(T.i32, 1)));
        // a fresh entry each step, even where precompiled array literals are static
        return generateArray(scope, { type: 'ArrayExpression', elements: [ { type: 'Identifier', name: kName }, { type: 'Identifier', name: vName } ] });
      } ],

      [ 'default', recordStep ]
    ];
    if (rec && ownIteration()) for (const c of cases) {
      const [ types, next ] = c;
      if (types === 'default' || types === TYPES.__porffor_generator || types === TYPES.string || types === TYPES.bytestring) continue;
      c[1] = () => {
        const v = tmp(scope, T.jsval);
        emitIf(scope, Bin('!=', T.jsval, rec, valUndefined()), () => assign(scope, v, recordStep()), () => assign(scope, v, coerceValue(next(), T.jsval)));
        return v;
      };
    }

    // a replaced Array.prototype[Symbol.iterator] iterates arrays through the record
    if (definedKeys.has('#arrayIterator')) cases.shift();
    const steps = shared ? cases.filter(([ types ]) => types === 'default' || types[0] === TYPES.array) : cases;

    // values from sync sources are awaited
    const nextVal = typeSwitch(scope, root, rootKnown, !isAwait ? steps
      : steps.map(([ types, next ]) => [ types, types === 'default' ? next : () => awaitValue(scope, next()) ]));

    setLocalWithType(scope, valName, false, nextVal);
    generateLoopBinding(scope, decl.left, identNode(valName));
    if (decl.body.type !== 'BlockStatement') wayMark(scope, decl.body);
    genStmt(scope, decl.body);
  });

  inferLoopEnd(scope);
  depth.pop();
  const loop = Loop(null, null, body, L);
  if (way) way.loops.get(decl.body).loop = loop;
  if (!fin) {
    stmt(scope, loop);
    return valUndefined();
  }

  finallyEnd(scope, fin, [ loop ], () => closeIterator(scope, rec, isAwait), false);
  return valUndefined();
};

const generateForIn = (scope, decl) => {
  const obj = tmp(scope, T.jsval, coerceValue(generate(scope, decl.right), T.jsval));

  if (decl.left.type === 'Identifier' && !isIdentAssignable(scope, decl.left.name))
    return internalThrow(scope, 'ReferenceError', `${decl.left.name} is not defined`);

  const objKnown = knownType(scope, getNodeType(scope, decl.right));
  const mayBeObject = objKnown == null || objKnown === TYPES.object;
  // shape is listed when walking a list of keys
  const listed = Const(T.u32, 0x10000);
  const objPtr = tmp(scope, T.u32), shape = tmp(scope, T.u32), pointer = tmp(scope, T.u32);
  const keys = tmp(scope, T.jsval);
  const counter = tmp(scope, T.i32), length = tmp(scope, T.i32);
  const listKeys = () => {
    assign(scope, shape, listed);
    assign(scope, keys, builtinCall(scope, '__Porffor_object_forInKeys', [ obj ]));
    assign(scope, length, LenGet(JvPtr(keys)));
  };
  assign(scope, objPtr, Const(T.u32, 0));
  if (mayBeObject) {
    assign(scope, shape, Const(T.u32, 0));
    emitIf(scope, Bin('==', T.i32, JvType(obj), Const(T.i32, TYPES.object)), () => {
      assign(scope, objPtr, JvPtr(obj));
      assign(scope, shape, Load('u16', objPtr, 6));
    });
    // inherited keys come after own ones, array index keys before others
    emitIf(scope, Bin('||', T.i32, Bin('||', T.i32, Bin('==', T.u32, shape, Const(T.u32, 0)),
      builtinCall(scope, '__Porffor_object_hasInheritedEnumerable', [ obj ], T.i32)),
      builtinCall(scope, '__Porffor_object_shapeHasIndexKey', [ shape ], T.i32)), listKeys, () => {
      assign(scope, length, Load('u16', objPtr, 0));
      assign(scope, pointer, Bin('+', T.u32, builtinCall(scope, '__Porffor_object_shapeDescriptors', [ shape ], T.i32), Const(T.u32, 8)));
    });
  } else listKeys();
  assign(scope, counter, Const(T.i32, 0));
  const deletes = () => builtinCall(scope, '__Porffor_object_deleteCount', [], T.i32);
  const startDeletes = globalThis.precompile ? null : reuse(scope, deletes());

  const L = fresh(scope), C = fresh(scope);
  const d = { type: 'forin', brk: L, cont: C, contViaBreak: true };
  consumePendingLabels(scope, d);
  depth.push(d);
  inferLoopStart(scope);

  const key = tmp(scope, T.jsval);
  const body = collect(scope, () => {
    stmt(scope, BlockStmt(collect(scope, () => {
      const listKey = () => assign(scope, key, ArrGet(JvPtr(keys), counter));
      const shapeKey = () => {
        emitIf(scope, Bin('||', T.i32, Bin('==', T.i32, Bin('&', T.i32, Load('u8', pointer, 8), Const(T.i32, 0b0100)), Const(T.i32, 0)), Bin('==', T.i32, Load('u8', pointer, 9), Const(T.i32, TYPES.symbol))),
          () => stmt(scope, Break(C)));
        assign(scope, key, Box(Load('u32', pointer, 4), Load('u8', pointer, 9)));
      };
      if (mayBeObject) emitIf(scope, Bin('==', T.u32, shape, listed), listKey, shapeKey);
        else listKey();

      // skip keys deleted since, builtins want the initial ones
      if (!globalThis.precompile) {
        let mayBeDeleted = Bin('||', T.i32, Bin('!=', T.i32, JvType(obj), Const(T.i32, TYPES.object)), Bin('!=', T.i32, deletes(), startDeletes));
        if (mayBeObject) mayBeDeleted = Bin('&&', T.i32, Bin('!=', T.u32, Load('u16', objPtr, 6), shape), mayBeDeleted);
        emitIf(scope, mayBeDeleted, () =>
          emitIf(scope, JvFalsy(builtinCall(scope, '__Porffor_object_forInHas', [ obj, key ])), () => stmt(scope, Break(C))));
      }

      generateLoopBinding(scope, decl.left, identNode(key[N_A]));
      const outerSlot = scope.forInSlot;
      const left = decl.left.type === 'VariableDeclaration' ? decl.left.declarations[0].id : decl.left;
      if (mayBeObject && decl.right.type === 'Identifier' && left.type === 'Identifier') scope.forInSlot = { obj: decl.right.name, key: left, objPtr, shape, counter, pointer };
      genStmt(scope, decl.body);
      scope.forInSlot = outerSlot;
    }), C));
    assign(scope, counter, Bin('+', T.i32, counter, Const(T.i32, 1)));
    if (mayBeObject) assign(scope, pointer, Bin('+', T.u32, pointer, Const(T.u32, 12)));
  });

  inferLoopEnd(scope);
  depth.pop();
  stmt(scope, Loop(Bin('!=', T.i32, counter, length), null, body, L));
  return valUndefined();
};

const generateSwitch = (scope, decl) => {
  // fast path: switch (Porffor.type(x)) over type literals -> a typeSwitch
  if (decl.discriminant.type === 'CallExpression' && decl.discriminant.callee.type === 'Identifier' && decl.discriminant.callee.name === '__Porffor_type') {
    const cases = [];
    let canTypeCheck = true;
    for (const x of decl.cases) {
      let type;
      if (!x.test) type = 'default';
      else if (x.test.type === 'Literal') type = x.test.value;
      else if (x.test.type === 'Identifier' && x.test.name.startsWith('__Porffor_TYPES_')) type = TYPES[x.test.name.slice('__Porffor_TYPES_'.length)];
      if (type !== undefined) cases.push([ type, x.consequent ]);
      else { canTypeCheck = false; break; }
    }

    if (canTypeCheck) {
      const xv = reuse(scope, generate(scope, decl.discriminant.arguments[0]));
      const xKnown = knownType(scope, getNodeType(scope, decl.discriminant.arguments[0]));
      const dd = { type: 'switch_typeswitch', brk: null, cont: null };
      consumePendingLabels(scope, dd);
      depth.push(dd);
      typeSwitch(scope, xv, xKnown, () => {
        const bc = [];
        let types = [];
        for (const [ type, consequent ] of cases) {
          types.push(type);
          if (consequent.length !== 0) {
            const ts = types;
            bc.push([ ts.includes('default') ? 'default' : ts, () => { genStmt(scope, { type: 'BlockStatement', body: consequent }); return valUndefined(); } ]);
            types = [];
          }
        }
        return bc;
      });
      depth.pop();
      return valUndefined();
    }
  }

  const discName = '#switch' + uniqId(scope);
  allocVar(scope, discName, false);
  setLocalWithType(scope, discName, false, decl.discriminant);

  const cases = decl.cases.slice();
  if (!cases.some(x => x.test == null)) cases.push({ test: null, consequent: [] });
  const N = cases.length;

  const switchL = fresh(scope);
  const dd = { type: 'switch', brk: switchL, cont: null };
  consumePendingLabels(scope, dd);
  depth.push(dd);

  const labels = cases.map(() => fresh(scope));

  // all string literal cases: only strings of a case's length can match it
  const stringCases = N > 4 && scope.locals[discName].type === T.jsval && cases.every(x => x.test == null || (x.test.type === 'Literal' && typeof x.test.value === 'string'));
  const comparisons = stringCases ? collect(scope, () => {
    const disc = Local(discName, T.jsval);
    const type = reuse(scope, JvType(disc));
    emitIf(scope, Bin('||', T.i32, Bin('==', T.i32, type, Const(T.i32, TYPES.string)), Bin('==', T.i32, type, Const(T.i32, TYPES.bytestring))), () => {
      const ptr = reuse(scope, JvPtr(disc));
      const length = reuse(scope, Load('i32', ptr, 0));
      const lengths = [ ...new Set(cases.filter(x => x.test).map(x => x.test.value.length)) ];
      for (const len of lengths) emitIf(scope, Bin('==', T.i32, length, Const(T.i32, len)), () => {
        // first code unit decides most cases, all of single character ones
        const first = len > 0 ? reuse(scope, Select(Bin('==', T.i32, type, Const(T.i32, TYPES.bytestring)), Load('u8', ptr, 4), Load('u16', ptr, 4))) : null;
        for (let i = 0; i < N; i++) {
          const value = cases[i].test?.value;
          if (value?.length !== len) continue;
          const match = len === 0 ? Const(T.i32, 1) : Bin('==', T.i32, first, Const(T.i32, value.charCodeAt(0)));
          emitIf(scope, len > 1 ? Bin('&&', T.i32, match, Call('porf_str_eq', [ disc, generate(scope, cases[i].test) ], T.i32)) : match, () => stmt(scope, Break(labels[N - 1 - i])));
        }
      });
    });
    stmt(scope, Break(labels[N - 1 - cases.findIndex(x => x.test == null)]));
  }) : collect(scope, () => {
    inferBranchStart(scope);
    for (let i = 0; i < N; i++) {
      if (cases[i].test) emitIf(scope, JvTruthy(generate(scope, { type: 'BinaryExpression', operator: '===', left: { type: 'Identifier', name: discName }, right: cases[i].test })),
        () => stmt(scope, Break(labels[N - 1 - i])));
    }
    inferBranchEnd(scope);
    // default is taken last, wherever it is
    stmt(scope, Break(labels[N - 1 - cases.findIndex(x => x.test == null)]));
  });

  let cur = BlockStmt(comparisons, labels[N - 1]);
  for (let j = 1; j < N; j++) {
    const caseBody = collect(scope, () => genStmt(scope, { type: 'BlockStatement', body: cases[j - 1].consequent }));
    cur = BlockStmt([ cur, ...caseBody ], labels[N - 1 - j]);
  }
  const lastBody = collect(scope, () => genStmt(scope, { type: 'BlockStatement', body: cases[N - 1].consequent }));

  depth.pop();
  stmt(scope, BlockStmt([ cur, ...lastBody ], switchL));
  return valUndefined();
};

const LOOP_TYPES = [ 'while', 'dowhile', 'for', 'forof', 'forin' ];
const getNearestLoop = (types = [ ...LOOP_TYPES, 'switch', 'switch_typeswitch' ]) => {
  for (let i = depth.length - 1; i >= 0; i--) {
    if (types.includes(depth[i].type)) return depth[i];
  }

  return null;
};

let pendingLabels = [];
const consumePendingLabels = (scope, d) => {
  if (pendingLabels.length === 0) return;
  scope.labels ??= new Map();
  for (const name of pendingLabels) scope.labels.set(name, d);
  pendingLabels = [];
};

const generateBreak = (scope, decl) => {
  const target = decl.label ? scope.labels.get(decl.label.name) : getNearestLoop();
  const fin = finallyCrossing(scope, target);
  if (fin) {
    finallyExit(scope, fin, fin.exits.push(() => generateBreak(scope, decl)));
    return valUndefined();
  }
  stmt(scope, Break(target.brk));
  return valUndefined();
};

const generateContinue = (scope, decl) => {
  const target = decl.label ? scope.labels.get(decl.label.name) : getNearestLoop(LOOP_TYPES);
  const fin = finallyCrossing(scope, target);
  if (fin) {
    finallyExit(scope, fin, fin.exits.push(() => generateContinue(scope, decl)));
    return valUndefined();
  }
  stmt(scope, target.contViaBreak ? Break(target.cont) : Continue(target.cont));
  return valUndefined();
};

const LOOP_STMTS = [ 'ForStatement', 'WhileStatement', 'DoWhileStatement', 'ForOfStatement', 'ForInStatement' ];
const generateLabel = (scope, decl) => {
  const name = decl.label.name;

  // every label directly on a loop can be continued to
  let target = decl.body;
  while (target.type === 'LabeledStatement') target = target.body;
  if (LOOP_STMTS.includes(target.type)) {
    pendingLabels.push(name);
    return generate(scope, decl.body);
  }

  const brk = fresh(scope);
  const d = { type: 'label', brk, cont: null };
  (scope.labels ??= new Map()).set(name, d);
  depth.push(d);
  const body = collect(scope, () => genStmt(scope, decl.body));
  depth.pop();
  stmt(scope, BlockStmt(body, brk));
  return valUndefined();
};

const generateThrow = (scope, decl) => {
  // precompile: `throw new SomeError('literal')` lowers to a pattern throw (no error object), same shape as ThrowNew
  if (globalThis.precompile && decl.argument.callee != null) {
    let constructor = decl.argument.callee.name;
    if (constructor && constructor.startsWith('__')) constructor = constructor.split('_').pop();

    const arg = decl.argument.arguments[0];
    if (constructor && (arg == null || arg.value != null)) {
      const message = arg == null ? '' : String(arg.value);
      const msg = message ? stringRef(scope, `#msg:${message}`, message) : Const(T.u32, 0);
      stmt(scope, ThrowNew(TYPES[constructor.toLowerCase()] ?? TYPES.error, msg));
      return;
    }
  }

  stmt(scope, Throw(coerceValue(generate(scope, decl.argument), T.jsval)));
};

// exits inside a try with a finalizer record themselves in #fin_pend and jump to the finalizer, which then completes them
// #fin_pend is 0 for normal completion, else 1 + index into fin.exits
const FIN_THROW = 1, FIN_RETURN = 2;
const finallyCrossing = (scope, target) => {
  const fin = scope.finallyStack?.[scope.finallyStack.length - 1];
  return fin && depth.indexOf(target) < fin.depthIndex ? fin : null;
};
const finallyExit = (scope, fin, kind) => {
  fin.taken.add(kind);
  assign(scope, Local(fin.pend, T.i32), Const(T.i32, kind));
  stmt(scope, Break(fin.brk));
};

const generateTry = (scope, decl) => {
  scope.hasTry = true;
  const fin = decl.finalizer ? finallyStart(scope) : null;
  const tryBody = collect(scope, () => genStmt(scope, decl.block));

  let protectedStmts;
  if (decl.handler) {
    const tmpName = '#catch_tmp' + (scope.catchId = (scope.catchId ?? 0) + 1);
    allocVar(scope, tmpName);
    const param = decl.handler.param;
    const catchBody = collect(scope, () => {
      if (scope.generator) emitIf(scope, Bin('==', T.jsval, Local(tmpName, T.jsval), JvConst(TYPES.__porffor_generator, 0)),
        () => stmt(scope, Throw(Local(tmpName, T.jsval))));
      if (param) generateVarDstr(scope, 'let', param, { type: 'Identifier', name: tmpName }, undefined, false);
      genStmt(scope, decl.handler.body);
    });
    protectedStmts = [ Try(tryBody, tmpName, catchBody) ];
  } else protectedStmts = tryBody;

  if (!fin) {
    for (const s of protectedStmts) stmt(scope, s);
    return;
  }

  // a finally block's value never completes the try
  finallyEnd(scope, fin, protectedStmts, () => {
    const inEval = scope.inEval;
    scope.inEval = null;
    genStmt(scope, decl.finalizer);
    scope.inEval = inEval;
  });
};

// exits generated between finallyStart and finallyEnd run the finalizer first
const finallyStart = scope => {
  const id = scope.catchId = (scope.catchId ?? 0) + 1;
  const fin = { brk: fresh(scope), pend: '#fin_pend' + id, val: '#fin_val' + id, catchName: '#catch_tmp' + id, depthIndex: depth.length, taken: new Set() };
  fin.exits = [
    () => stmt(scope, Throw(Local(fin.val, T.jsval))),
    () => generateReturn(scope, { type: 'ReturnStatement', argument: scope.retType === T.none ? null : identNode(fin.val) })
  ];
  allocVar(scope, fin.pend, false, T.i32);
  allocVar(scope, fin.val);
  assign(scope, Local(fin.pend, T.i32), Const(T.i32, 0));
  (scope.finallyStack ??= []).push(fin);
  return fin;
};

const finallyEnd = (scope, fin, protectedStmts, finalize, catchThrows = true) => {
  scope.finallyStack.pop();

  // anything thrown out of the protected region is held while the finalizer runs
  if (catchThrows) {
    allocVar(scope, fin.catchName);
    const catchAll = collect(scope, () => {
      assign(scope, Local(fin.val, T.jsval), Local(fin.catchName, T.jsval));
      assign(scope, Local(fin.pend, T.i32), Const(T.i32, FIN_THROW));
    });
    protectedStmts = [ Try(protectedStmts, fin.catchName, catchAll) ];
    fin.taken.add(FIN_THROW);
  }
  stmt(scope, BlockStmt(protectedStmts, fin.brk));

  finalize();

  let code = 1;
  for (const exit of fin.exits) {
    if (fin.taken.has(code)) emitIf(scope, Bin('==', T.i32, Local(fin.pend, T.i32), Const(T.i32, code)), exit);
    code++;
  }
};

const generateMeta = (scope, decl) => {
  if (decl.meta.name === 'new' && decl.property.name === 'target') {
    // new.target: the hidden #newtarget param (the constructor when invoked via `new`)
    if (decl._undefined) return valUndefined();
    if (decl._binding) return generate(scope, decl._binding);
    if (scope.constr) return Local('#newtarget', T.jsval);

    // todo: access upper-scoped new.target
    return valUndefined();
  }

  // todo: import.meta
  return internalThrow(scope, 'Error', `porffor: meta property ${decl.meta.name}.${decl.property.name} is not supported yet`);
};

const printStaticStr = (scope, str) => {
  if (str.length === 0) return [];
  let literal = '';
  for (let i = 0; i < str.length; i++) literal += '\\' + str.charCodeAt(i).toString(8).padStart(3, '0');
  return [ RawC`printf("%.*s", ${str.length}, "${literal}");` ];
};

const byteStringable = str => {
  for (let i = 0; i < str.length; i++) {
    if (str.charCodeAt(i) > 0xFF) return false;
  }

  return true;
};

// big regexp unicode tables and v-mode classes are only linked in when some string could name them / be v flags
const hasVFlag = str => {
  if (str.length === 0 || !str.includes('v')) return false;
  for (let i = 0; i < str.length; i++) {
    const c = str.charCodeAt(i);
    if (c !== 100 && c !== 103 && c !== 105 && c !== 109 && c !== 115 && c !== 117 && c !== 118 && c !== 121) return false;
  }
  return true;
};

const makeString = (scope, str) => {
  if (!globalThis.precompile) {
    if (!('__Porffor_regex_ucdScUsed' in funcIndex) && (str.includes('sc=') || str.includes('scx=') || str.includes('Script'))) {
      includeBuiltin(scope, '__Porffor_regex_ucdScUsed');
    }
    if (!('__Porffor_regex_ucdStrsUsed' in funcIndex) && str.includes('Emoji')) {
      includeBuiltin(scope, '__Porffor_regex_ucdStrsUsed');
    }
    if (!('__Porffor_regex_vUsed' in funcIndex) && hasVFlag(str)) {
      includeBuiltin(scope, '__Porffor_regex_vUsed');
    }
  }
  const bytestring = byteStringable(str);
  const strType = bytestring ? TYPES.bytestring : TYPES.string;
  typeUsed(scope, strType);

  if (str.length === 0) return valOf(Const(T.u32, 0), strType);

  return valOf(stringRef(scope, `#str:${bytestring ? 'b' : 's'}:${str}`, str, !bytestring), strType);
};

// static template items of an all-constant array literal, else null
const constArrayItems = (scope, decl) => {
  const items = [];
  for (const x of decl.elements) {
    if (x == null) { items.push({ hole: true }); continue; }
    if (x.type === 'ArrayExpression') {
      const inner = constArrayItems(scope, x);
      if (inner == null) return null;
      items.push({ items: inner });
      continue;
    }
    let value = x.type === 'Literal' && x.regex == null && x.bigint == null ? x.value : undefined;
    if (x.type === 'UnaryExpression' && x.operator === '-' && x.argument.type === 'Literal' && typeof x.argument.value === 'number') value = -x.argument.value;
    if (typeof value === 'number') items.push({ num: value });
      else if (typeof value === 'boolean') items.push({ jvType: TYPES.boolean, payload: value ? 1 : 0 });
      else if (value === null && x.type === 'Literal') items.push({ jvType: TYPES.object, payload: 0 });
      else if (typeof value === 'string') {
        const str = makeString(scope, value);
        if (nKind(str) === K.JvConst) items.push({ jvType: str[N_A], payload: str[N_B] });
          else if (nKind(str) === K.Box && nKind(str[N_A]) === K.DataRef && nKind(str[N_B]) === K.Const) items.push({ str: str[N_A][N_A], jvType: str[N_B][N_A] });
          else return null;
      } else return null;
  }
  return items;
};

const staticArraySeg = (scope, items) => {
  const mapped = items.map(x => x.items ? { arr: staticArraySeg(scope, x.items) } : x);
  const byteLen = 16 + items.length * 8;
  const seg = globalThis.precompile ? new Array(byteLen).fill(0) : { length: byteLen, staticArray: mapped };
  if (globalThis.precompile) seg.staticArray = mapped;
  return dataSeg(unitOf(scope), null, seg);
};

// c compilers are quadratic on huge functions, split top-level code past this
const INIT_SIZE = 32;
const isData = node => node?.type === 'Literal' || (node?.type === 'UnaryExpression' && isData(node.argument)) || (node?.type === 'ArrayExpression' && node.elements.every(isData)) ||
  (node?.type === 'ObjectExpression' && node.properties.every(x => !x.computed && isData(x.value)));
// whether a literal's items only use globals, or for huge ones in functions, are all literals
const splitsLiteral = (scope, items) => !scope.inEval && !globalThis.precompile && (scope.topLevel && !scope.loops ?
  items.length > INIT_SIZE && !scope.overrideThis && !findAny(items, n => n.type === 'Identifier' && (n.name in scope.locals || n._closureFunc?.type === 'Program')) :
  items.length > 1024 && items.every(x => isData(x?.type === 'Property' ? x.value : x)));
// the first items stay in the literal, spread adds the rest
const generateSplitLiteral = (scope, decl, key, spread) => {
  const items = decl[key];
  const literal = reuse(scope, generate(scope, { ...decl, [key]: items.slice(0, INIT_SIZE) }));
  for (let i = INIT_SIZE; i < items.length; i += INIT_SIZE) {
    const part = { type: 'CallExpression', callee: identNode(spread), arguments: [ identNode('#literal'), { type: decl.type, [key]: items.slice(i, i + INIT_SIZE) } ] };
    const func = generateInit(scope, [ { type: 'ExpressionStatement', expression: part } ], scope.unit, scope.strict, scope.namedFuncBindings, [ identNode('#literal') ]);
    stmt(scope, Call(func.index, [ literal ], T.none));
  }
  return literal;
};

const generateArray = (scope, decl, name = '$undeclared', staticAlloc = false) => {
  const elements = decl.elements;
  if (!globalThis.precompile && !staticAlloc && !decl._staticAlloc && elements.length > 0) {
    const items = constArrayItems(scope, decl);
    if (items) {
      typeUsed(scope, TYPES.array);
      return valOf(reuse(scope, Call('porf_arr_clone_static', [ DataRef(staticArraySeg(scope, items)) ], T.u32)), TYPES.array);
    }
  }
  // [ ...x ]: made with x's length in mind
  if (!globalThis.precompile && !staticAlloc && !decl._staticAlloc && elements.length === 1 && elements[0]?.type === 'SpreadElement') {
    typeUsed(scope, TYPES.array);
    return builtinCall(scope, '__Porffor_array_ofSpread', [ generate(scope, elements[0].argument) ]);
  }
  if (splitsLiteral(scope, elements) && elements.every(x => x && x.type !== 'SpreadElement') && !definedKeys.has('#arrayIterator')) return generateSplitLiteral(scope, decl, 'elements', '__Porffor_array_spread');
  const length = elements.length;
  const capacity = Math.max(length, 2);

  const allocSize = 16 + capacity * 8;

  let pointer;
  const isStatic = staticAlloc || decl._staticAlloc;
  const denseFixed = !isStatic && length >= 2 && elements.every(e => e != null && e.type !== 'SpreadElement');
  if (isStatic) {
    const uniqueName = name === '$undeclared' ? name + uniqId(scope) : name;
    pointer = dataRef(unitOf(scope), `#staticarr:${uniqueName}`, zeroSeg(allocSize));
  } else if (denseFixed) {
    pointer = reuse(scope, Call('porf_arr_new_raw', [ Const(T.i32, length) ], T.u32));
  } else {
    pointer = reuse(scope, Call('porf_arr_new', [ Const(T.i32, 0), Const(T.i32, capacity) ], T.u32));
  }
  if (isStatic) {
    stmt(scope, LenSet(pointer, Const(T.i32, 0)));
    stmt(scope, Store('u32', pointer, 4, Bin('+', T.u32, pointer, Const(T.u32, 16))));
    stmt(scope, Store('i32', pointer, 8, Const(T.i32, capacity)));
  }

  // fast path: store leading non-spread elements straight into their slots (a jsval each)
  // a collection while evaluating elements can make the array old
  let i = 0, collected = false;
  for (; i < length; i++) {
    if (elements[i] == null) continue;
    if (elements[i].type === 'SpreadElement') break;

    const before = curBlock(scope).length;
    const value = elements[i].type === 'Literal' && typeof elements[i].value === 'number'
      ? valNum(elements[i].value)
      : generate(scope, elements[i]);
    collected ||= mayCollect(value) || mayCollect(curBlock(scope).slice(before));
    stmt(scope, ArrSet(pointer, Const(T.u32, i), value, collected));
  }

  // direct length = number of leading elements stored
  if (!denseFixed) stmt(scope, LenSet(pointer, Const(T.i32, i)));

  for (; i < length; i++) {
    if (elements[i] == null) {
      stmt(scope, ArrLenSet(pointer, Bin('+', T.i32, LenGet(pointer), Const(T.i32, 1))));
      continue;
    }

    const element = elements[i];
    if (element.type === 'SpreadElement') {
      exprStmt(scope, builtinCall(scope, '__Porffor_array_spread', [ valOf(pointer, TYPES.array), generate(scope, element.argument) ]));
      continue;
    }

    const push = includeBuiltin(scope, '__Array_prototype_push');
    exprStmt(scope, Call(push.index, buildDirectArgs(scope, decl, push, [ generate(scope, element) ], null, valOf(pointer, TYPES.array)), push.retType ?? T.jsval));
  }

  typeUsed(scope, TYPES.array);
  return valOf(pointer, TYPES.array);
};

// only computed keys need ToPropertyKey, static ones already are keys
const toPropertyKey = (scope, key, computed = false) =>
  computed ? builtinCall(scope, '__ecma262_ToPropertyKey', [ nType(key) === T.jsval ? key : valNumber(key) ]) : key;

// unknown receivers share typed array access, but not in typed array builtins, nor in the shared dispatch functions
// (one of each in a program, which unknown receivers outside arrays call: a typed array there was a second call)
const sharesTypedArrays = (scope, known) => known == null && !/^#shared_/.test(scope.name) &&
  !(globalThis.precompile && /^__(TypedArray_prototype|Porffor_typedArray)_/.test(scope.name));

// one with a length of its own: the loop was only made for those (genFloatLoop)
const fixedView = (scope, obj) => nKind(obj) === K.Local && !!scope.loopTypes?.has(obj[N_A]);
// views on resizable buffers have length -1 and compute it from their buffer
const typedArrayLength = (scope, obj, slow = '__Porffor_typedArray_length') => {
  if (fixedView(scope, obj)) return LenGet(JvPtr(obj));
  const len = reuse(scope, LenGet(JvPtr(obj)));
  return Select(Bin('==', T.i32, len, Const(T.i32, -1)), builtinCall(scope, slow, [ obj ], T.i32), len);
};

// an element's type in C: arrays of different types may be over the same memory, which C otherwise takes for impossible
const viewed = ctype => ctype === 'u8' || ctype === 'i8' ? ctype : 'v' + ctype;
const typedArrayElements = {
  [TYPES.uint8array]: [ 'u8', 1, false ],
  [TYPES.uint8clampedarray]: [ 'u8', 1, false ],
  [TYPES.int8array]: [ 'i8', 1, true ],
  [TYPES.uint16array]: [ 'u16', 2, false ],
  [TYPES.int16array]: [ 'i16', 2, true ],
  [TYPES.uint32array]: [ 'u32', 4, false ],
  [TYPES.int32array]: [ 'i32', 4, true ],
  [TYPES.float16array]: [ 'u16', 2, false ],
  [TYPES.float32array]: [ 'f32', 4, true ],
  [TYPES.float64array]: [ 'f64', 8, true ],
  [TYPES.bigint64array]: [ 'i64', 8, true ],
  [TYPES.biguint64array]: [ 'i64', 8, false ]
};

// typed arrays whose elements are numbers, inlined at sites that do not know the receiver's type
const numberTypedArrays = TYPED_ARRAY_TYPES.filter(t => typedArrayElements[t] != null && typedArrayElements[t][0] !== 'i64');

const typedArrayElementAddr = (obj, idx, size) =>
  Bin('+', T.u32, Load('u32', JvPtr(obj), 4), size === 1 ? idx : Bin('*', T.u32, idx, Const(T.u32, size)));

// stores also need a writable (not immutable) buffer
// behind a BigInt merge only the c conversion folds
const indexConvert = () => mayHaveBigInt && !globalThis.precompile ? CONVERT_CHECKED : 0;

const typedArrayIndex = (scope, obj, prop, write = false) => {
  const int = exactInt(numValue(prop), true);
  if (int) {
    const i = reuse(scope, int[0]);
    return {
      i,
      idx: Convert(T.u32, i, 0),
      valid: Bin('<', T.u64, Convert(T.u64, i, 0), Convert(T.u64, Convert(T.u32, typedArrayLength(scope, obj, write ? '__Porffor_typedArray_writeLength' : '__Porffor_typedArray_length')), 0))
    };
  }
  const num = reuse(scope, numValue(prop));
  const idx = reuse(scope, Convert(T.u32, num, indexConvert()));
  return {
    idx,
    valid: Bin('&&', T.i32,
      Bin('==', T.i32, num, Convert(T.f64, idx, 0)),
      Bin('<', T.u32, idx, Convert(T.u32, typedArrayLength(scope, obj, write ? '__Porffor_typedArray_writeLength' : '__Porffor_typedArray_length'))))
  };
};

const typedArrayInt = (obj, idx, t) => Load(viewed(typedArrayElements[t][0]), typedArrayElementAddr(obj, idx, typedArrayElements[t][1]), 4);

// idx must be in bounds
const typedArrayLoad = (scope, obj, idx, t) => {
  const [ ctype, size, signed ] = typedArrayElements[t];
  const loaded = Load(viewed(ctype), typedArrayElementAddr(obj, idx, size), 4);
  if (t === TYPES.float16array) return coerceValue(builtinCall(scope, '__Porffor_dataview_f16ToF64', [ loaded ]), T.jsval);
  const big = ctype === 'i64' ? builtinCall(scope, signed ? '__Porffor_bigint_fromS64' : '__Porffor_bigint_fromU64', [ loaded ]) : null;
  return big
    ? (nType(big) === T.jsval ? big : Box(big, Const(T.i32, TYPES.bigint)))
    : Box(ctype === 'f32' || ctype === 'f64' ? loaded : Convert(T.f64, loaded, signed ? CONVERT_SIGNED : 0), Const(T.i32, TYPES.number));
};

// the statement just made is for element i of a typed array known to be a t; inRange: what it does where i is in range
const markTypedIndex = (scope, obj, i, t, inRange) => {
  // 64 bits: base and index are one addressing mode then
  if (i && !globalThis.precompile && !runsOnce(scope) && t !== TYPES.float16array && typedArrayElements[t][0] !== 'i64')
    markTyped(curBlock(scope).at(-1), obj, i, t, at => inRange(Bin('+', T.u64, Convert(T.u64, at, 0), typedArrayElements[t][1] === 1 ? Convert(T.u64, i, 0) : Bin('*', T.u64, Convert(T.u64, i, 0), Const(T.u64, typedArrayElements[t][1])))), fixedView(scope, obj));
};

// isT: obj is known to be one, not in a case for it
const typedArrayGet = (scope, obj, prop, t, as = null, isT = false) => {
  const { i = null, idx, valid } = typedArrayIndex(scope, obj, prop);
  const [ ctype, , signed ] = typedArrayElements[t], real = ctype === 'f32' || ctype === 'f64';
  // see elementAs
  if (as != null && typedArrayElements[t][0] !== 'i64') {
    const float = t === TYPES.float16array || t === TYPES.float32array || t === TYPES.float64array;
    const type = as === T.i32 && !float ? (t === TYPES.uint32array ? T.u32 : T.i32) : T.f64;
    const n = tmp(scope, type);
    const load = () => numValue(typedArrayLoad(scope, obj, idx, t));
    emitIf(scope, valid, () => assign(scope, n, type === T.f64 ? load() : typedArrayInt(obj, idx, t)), () => assign(scope, n, Const(type, type === T.f64 ? NaN : 0)));
    if (isT) markTypedIndex(scope, obj, i, t, addr => [ Assign(n, type !== T.f64 || real ? Load(viewed(ctype), addr, 4) : Convert(T.f64, Load(viewed(ctype), addr, 4), signed ? CONVERT_SIGNED : 0)) ]);
    return valNumber(numValue(n));
  }
  const res = tmp(scope, T.jsval);
  emitIf(scope, valid, () => assign(scope, res, typedArrayLoad(scope, obj, idx, t)), () => assign(scope, res, valUndefined()));
  if (isT) markTypedIndex(scope, obj, i, t, addr => [ Assign(res, Box(real ? Load(viewed(ctype), addr, 4) : Convert(T.f64, Load(viewed(ctype), addr, 4), signed ? CONVERT_SIGNED : 0), Const(T.i32, TYPES.number))) ]);
  return res;
};

const typedArraySet = (scope, obj, prop, t, v, isT = false) => {
  const [ ctype, size ] = typedArrayElements[t];
  let n;
  if (ctype === 'i64') {
    n = reuse(scope, builtinCall(scope, '__ecma262_ToBigInt', [ v ]));
  } else if (isRawNum(v)) {
    n = reuse(scope, numValue(v));
  } else {
    n = tmp(scope, T.f64);
    emitIf(scope, JvIsNum(v),
      () => assign(scope, n, JvNum(v)),
      () => assign(scope, n, numValue(builtinCall(scope, '__ecma262_ToNumber', [ v ]))));
  }

  const { i = null, idx, valid } = typedArrayIndex(scope, obj, prop, true);
  const convert = () => ctype === 'i64' ? builtinCall(scope, '__Porffor_bigint_toI64', [ n ])
    : ctype === 'f32' || ctype === 'f64' ? n
    : t === TYPES.float16array ? coerceValue(builtinCall(scope, '__Porffor_dataview_f64ToF16', [ n ]), T.u32)
    : t === TYPES.uint8clampedarray ? Convert(T.u32, Un('nearest', T.f64, Bin('min', T.f64, n, Const(T.f64, 255))), 0)
    : toUint32(scope, n);
  const marks = isT && i && !globalThis.precompile && ctype !== 'i64' && t !== TYPES.float16array, once = marks ? reuse(scope, convert()) : null;
  emitIf(scope, valid, () => {
    const addr = reuse(scope, typedArrayElementAddr(obj, idx, size));
    stmt(scope, Store(viewed(ctype), addr, 4, once ?? convert()));
  });
  if (marks) markTypedIndex(scope, obj, i, t, addr => [ Store(viewed(ctype), addr, 4, once) ]);
};

// the statement just made reads element k of o into res, or stores v there
const markIndexed = (scope, o, k, res, v = null, twoWays = false, prefetch = false) => {
  if (globalThis.precompile || runsOnce(scope) || !(isRawNum(k) || nKind(k) === K.Const || (nKind(k) === K.Box && nKind(k[N_B]) === K.Const && k[N_B][N_A] === TYPES.number))) return;
  const int = exactInt(numValue(k), true);
  if (int) markElement(curBlock(scope).at(-1), o, int[0], res, v, twoWays,
    prefetch ? collect(scope, () => prefetchAhead(scope, res, JvPtr(o), Bin('+', T.u32, Convert(T.u32, int[0], 0), Const(T.u32, PREFETCH_AHEAD)))) : null);
};

// typed arrays whose type isn't known: what they do alike is made once, a Float32Array (a game's vertices) in place and
// the others through porf_ta_load and porf_ta_store
const plainTypedArrays = numberTypedArrays.filter(t => t !== TYPES.float16array);
const isPlainTypedArray = type => {
  const runs = [];
  for (const t of plainTypedArrays) if (runs.length > 0 && t === runs[0][1] + 1) runs[0][1] = t; else runs.unshift([ t, t ]);
  return runs.map(([ from, to ]) => Bin('<=', T.u32, Bin('-', T.u32, Convert(T.u32, type, 0), Const(T.u32, from)), Const(T.u32, to - from)))
    .reduce((a, b) => Bin('||', T.i32, a, b), Bin('==', T.i32, type, Const(T.i32, TYPES.float32array)));
};
const typedArrayGetAny = (scope, obj, prop, type) => {
  const { idx, valid } = typedArrayIndex(scope, obj, prop);
  const res = tmp(scope, T.jsval);
  emitIf(scope, valid, () => {
    const data = reuse(scope, Load('u32', JvPtr(obj), 4)), n = tmp(scope, T.f64);
    emitIf(scope, Bin('==', T.i32, type, Const(T.i32, TYPES.float32array)),
      () => assign(scope, n, Load(viewed('f32'), Bin('+', T.u32, data, Bin('*', T.u32, idx, Const(T.u32, 4))), 4)),
      () => assign(scope, n, Call('porf_ta_load', [ type, data, idx ], T.f64)));
    assign(scope, res, Box(n, Const(T.i32, TYPES.number)));
  }, () => assign(scope, res, valUndefined()));
  return res;
};
const typedArraySetAny = (scope, obj, prop, type, v) => {
  let n;
  if (isRawNum(v)) n = reuse(scope, numValue(v));
  else {
    n = tmp(scope, T.f64);
    emitIf(scope, JvIsNum(v), () => assign(scope, n, JvNum(v)), () => assign(scope, n, numValue(builtinCall(scope, '__ecma262_ToNumber', [ v ]))));
  }
  const { idx, valid } = typedArrayIndex(scope, obj, prop, true);
  emitIf(scope, valid, () => {
    const data = reuse(scope, Load('u32', JvPtr(obj), 4));
    emitIf(scope, Bin('==', T.i32, type, Const(T.i32, TYPES.float32array)),
      () => stmt(scope, Store(viewed('f32'), Bin('+', T.u32, data, Bin('*', T.u32, idx, Const(T.u32, 4))), 4, n)),
      () => stmt(scope, Call('porf_ta_store', [ type, data, idx, n ], T.none)));
  });
};

// array holes may be shadowed by underlying object accessors or inherited indexed props
const arrayIndexGet = (scope, ptr, idx) => {
  if (globalThis.precompile) return ArrGet(ptr, idx);

  // holes read as undefined, so only an undefined result needs the slow check
  const res = tmp(scope, T.jsval);
  assign(scope, res, ArrGet(ptr, idx));
  emitIf(scope, Bin('==', T.i32, JvType(res), Const(T.i32, TYPES.undefined)),
    () => assign(scope, res, builtinCall(scope, '__Porffor_array_undefinedGet', [ Box(ptr, Const(T.i32, TYPES.array)), idx ])));
  return res;
};

const denseArrayIndexKey = (scope, prop) => {
  const int = exactInt(numValue(prop), true);
  if (int) {
    const i = reuse(scope, int[0]);
    return { idx: Convert(T.u32, i, 0), valid: Bin('<=', T.u64, Convert(T.u64, i, 0), Const(T.u64, 2147483646)) };
  }
  const num = reuse(scope, numValue(prop));
  const idx = reuse(scope, Convert(T.u32, num, indexConvert()));
  return {
    idx,
    valid: Bin('&&', T.i32,
      Bin('==', T.i32, num, Convert(T.f64, idx, 0)),
      Bin('<=', T.i32, idx, Const(T.u32, 2147483646)))
  };
};

// anonymous functions under computed keys are named at runtime (SetFunctionName)
const nameByKey = (scope, value, key, computed, kind) => {
  if (!computed || !isFuncType(value.type) || value.id) return generate(scope, value);

  const fn = reuse(scope, generate(scope, value));
  exprStmt(scope, builtinCall(scope, '__Porffor_function_setName', [ fn, key, makeString(scope, kind === 'get' || kind === 'set' ? kind + ' ' : '') ]));
  return fn;
};

// A place that makes objects has a word of its unit's data: the room the objects made there turned out to need
// (__Porffor_object_newAt). Code that runs once has none: nothing is made there again.
// PORF_NO_NEW_SITES=1 at compile time leaves it out; PORF_NEW_SITES_OFF=1 at run time makes a build with it give
// the room it would without (one program, both ways). birds: 113,893 of 250,000 live objects had their values apart
// from their header, 5,107 with it; 450 MB alive to 427; a frame of flight 24.2 M cycles against 25.0 M and 156 K
// last-level cache misses against 180 K (16 alternating runs, the processor's counters). Timed on a laptop whose
// clock sags as it heats, the same builds had come out the other way round
let newSites = Object.create(null);
const newSite = scope => {
  const unit = unitOf(scope);
  const s = newSites[unit] ??= { count: 0, chunk: null };
  const index = s.count++ % 256;
  if (index === 0) s.chunk = dataSeg(unit, `#newsite:${unit}:${s.count}`, new Array(256 * 4).fill(0));
  const chunk = DataRef(s.chunk);
  return index === 0 ? chunk : Bin('+', T.i32, chunk, Const(T.i32, index * 4));
};
const sitedNew = scope => !globalThis.precompile && !runsOnce(scope) && process.env.PORF_NO_NEW_SITES == null;

const generateObject = (scope, decl) => {
  if (splitsLiteral(scope, decl.properties) && !decl._home?._refs && decl.properties.every(x => x.kind === 'init' && !x.computed && x.key.name !== '__proto__' && x.key.value !== '__proto__'))
    return generateSplitLiteral(scope, decl, 'properties', '__Porffor_object_spread');

  // static keys are stored as values (inline, the capacity covers them) and their shape cached per site
  // values first: stores right after the allocation take no barrier
  let obj;
  const vals = [], keys = new Set();
  // a shape per key is not worth it for big literals
  let slot = decl.properties.length > 1024 ? -1 : 0;
  const put = (i, val) => {
    stmt(scope, Store('f64', JvPtr(obj), 16 + 8 + i * 8 + ((i >> 3) << 3), JvNum(val)));
    stmt(scope, Store('u8', JvPtr(obj), 16 + i + ((i >> 3) << 6), JvType(val)));
  };
  const alloc = () => {
    const room = Const(T.i32, slot < 0 ? 2 : Math.max(decl.properties.length, 2));
    obj = reuse(scope, sitedNew(scope) ? builtinCall(scope, '__Porffor_object_newAt', [ room, newSite(scope) ])
      : builtinCall(scope, '__Porffor_object_new', [ room ]));
    for (let i = 0; i < vals.length; i++) put(i, vals[i]);
    if (vals.length > 0) stmt(scope, Store('u16', JvPtr(obj), 0, Const(T.i32, vals.length)));
  };
  // methods read the home object binding
  if (decl._home?._refs) {
    alloc();
    writeBinding(scope, decl._home, obj, TYPES.object);
  }
  const setShape = () => {
    if (runsOnce(scope)) {
      exprStmt(scope, builtinCall(scope, '__Porffor_object_literalShape', [ obj, dataRef(unitOf(scope), '#shapescratch', zeroSeg(4)),
        generate(scope, { type: 'ArrayExpression', elements: [ ...keys ].map(k => ({ type: 'Literal', value: k })) }) ]));
      return;
    }
    const site = reuse(scope, icSlot(scope));
    emitIf(scope, Bin('==', T.u32, Load('u32', site, 0), Const(T.u32, 0)),
      () => exprStmt(scope, builtinCall(scope, '__Porffor_object_literalShape', [ obj, site,
        generate(scope, { type: 'ArrayExpression', elements: [ ...keys ].map(k => ({ type: 'Literal', value: k })) }) ])),
      () => stmt(scope, Store('u16', JvPtr(obj), 6, Load('u32', site, 0))));
  };
  // end the inline run
  const settle = () => {
    if (!obj) alloc();
    if (slot > 0) setShape();
    slot = -1;
  };

  for (const x of decl.properties) {
    let { type, argument, computed, kind, value, method } = x;

    // accessors are method definitions too
    if (method || kind === 'get' || kind === 'set') {
      value._method = true;
      value._noGlobalThis = true;
      value._ownerClass = decl;
    }

    if (type === 'SpreadElement') {
      settle();
      exprStmt(scope, builtinCall(scope, '__Porffor_object_spread', [ obj, generate(scope, argument) ]));
      continue;
    }

    const key = getProperty(x, true);
    // the prototype re-roots the shape, keys after it are added one by one
    if (!computed && !x.shorthand && !method && kind === 'init' && key.value === '__proto__') {
      settle();
      exprStmt(scope, builtinCall(scope, '__Porffor_object_setPrototype', [ obj, generate(scope, value) ]));
      continue;
    }

    if (isFuncType(value.type)) {
      let id = value.id;
      let noFuncIndex = false, jsName;

      // todo: support computed names properly
      if (typeof key.value === 'string' && !id) {
        id = { type: 'Identifier', name: kind === 'get' || kind === 'set' ? `${kind} ${key.value}` : key.value };
        noFuncIndex = true;
        // internal names have a #
        if (key.value.includes('#')) jsName = id.name;
      }

      // keep closure owner identity for semantic capture resolution
      value = { ...value, id, _noFuncIndex: noFuncIndex, _jsName: jsName, _closureSource: value._closureSource ?? value };
    }

    const hash = slot >= 0 && !computed && kind === 'init' && !keys.has(key.value)
      ? ctHash({ property: { name: key.value } }) : null;
    if (hash != null) {
      keys.add(key.value);
      // a later value may reassign a variable this one read
      const val = snapshot(scope, coerceValue(generate(scope, value), T.jsval));
      if (obj) {
        put(slot, val);
        stmt(scope, Store('u16', JvPtr(obj), 0, Const(T.i32, slot + 1)));
        stmt(scope, If(canReferenceCheck(scope, val), [ GcBarrier(JvPtr(obj), Const(T.i32, TYPES.object), 1) ]));
      } else vals.push(val);
      slot++;
    } else {
      settle();
      const k = reuse(scope, toPropertyKey(scope, generate(scope, key), computed));
      exprStmt(scope, builtinCall(scope, `__Porffor_object_expr_${kind}`, [ obj, k, nameByKey(scope, value, k, computed, kind) ]));
    }
  }

  settle();

  typeUsed(scope, TYPES.object);
  return obj;
};

// inline own hit, else the builtin: words direct mapped by (shape ^ shape >> 2) & 3, each (shape << 16) | slot index
// A site's inline hit: its inline entry (icSite's `fast`: a shape, then where that shape keeps the key's value and its
// type, as u16 offsets from the object's values) against the receiver's shape. One compare and two loads of the
// entry, where the four own words of the site (picked by the shape's low bits, with a second try) took a dozen
// operations: the runtime keeps the entry on the shape the site sees most (__Porffor_object_icFastOwn), and the rest
// of the site's shapes are found by get_ic and set_ic in its own words as before.
// A receiver that is no object, or null, reads as shape 0: memory's first 16 bytes are zero and never written
// (render.js places nothing there), and no entry holds 0 (an empty one holds -1)
const icHit = (scope, o, fast) => {
  const ptr = reuse(scope, Select(Bin('==', T.i32, JvType(o), Const(T.i32, TYPES.object)), JvPtr(o), Const(T.u32, 0)));
  const shape = reuse(scope, Load('u16', ptr, 6));
  // only loaded on a hit
  const values = Load('u32', ptr, 12);
  const value = Bin('+', T.u32, values, Load('u16', fast, 4));
  const type = Bin('+', T.u32, values, Load('u16', fast, 6));
  return [ value, type, Bin('==', T.u32, Load('u32', fast, 0), shape), ptr, shape ];
};
// PORF_IC_COUNT=1 at compile time: each inline read and store counted at its site by what held (render.js, porf_ic_count)
const icCount = (scope, s, kind, hit, proto, key) => {
  if (!process.env.PORF_IC_COUNT || globalThis.precompile) return;
  exprStmt(scope, Call('porf_ic_count', [ s, Const(T.i32, kind), hit, proto ?? Const(T.i32, 0), JvPtr(key) ], T.i32));
};
// type feedback: a property read's site named by its unit and its place in that unit's source, which a rebuild of the
// same source keeps. A training build (PORF_TYPE_PROFILE=1) numbers its sites and writes the names to
// PORF_TYPE_PROFILE=<file>.sites.json beside the run's counts; scripts/type-feedback.mjs joins the two, and a build
// with PORF_TYPE_FEEDBACK=<file> reads what each site returned (a mask of types, siteTypes)
let typeSiteKeys, typeFeedback;
// (a member expression porffor made itself, as x.y++ makes, has no place of its own: its property's or object's)
const typeSiteKey = (scope, node) => unitOf(scope) + ':' + (node.start ?? node.property?.start ?? node.object?.start ?? 'none');
const typeSiteId = (scope, node) => {
  typeSiteKeys.push(typeSiteKey(scope, node));
  return typeSiteKeys.length;
};
// bits of the mask, as the runtime records them: 0 undefined, 1 number, 2 boolean, 3 object, 4 array, 5 function,
// 6 string, 7 typed array, 8 anything else
const TYPE_MASK_NUMBER = 1 << 1;
const siteTypes = (scope, node) => typeFeedback?.[typeSiteKey(scope, node)]?.[0] ?? null;

// type feedback's first use: a function's consts initialized by a read every training run saw give a number are
// held as doubles in a fast copy of the function, checked once where each is set; a value not a number goes on in a
// generic copy from that statement (the two keep the same locals, so nothing needs moving). Only where a jump between
// the copies at a statement's end is sound: no closures (their environments), try, generators, async or arguments in
// the function, and none of those consts inside for-of, for-in or switch (state of their own in each copy)
const FEEDBACK_MIN_READS = 1000;
// whether an expression is a number whenever the reads in it give what training saw (reads.hot: one of them hot and
// number-only): arithmetic but + is a number unless BigInt, + of two numbers, Math's functions, consts planned above
const feedbackMath = new Set([ 'abs', 'acos', 'acosh', 'asin', 'asinh', 'atan', 'atan2', 'atanh', 'cbrt', 'ceil', 'cos', 'cosh', 'exp', 'expm1', 'floor', 'fround', 'hypot', 'imul', 'log', 'log10', 'log1p', 'log2', 'max', 'min', 'pow', 'random', 'round', 'sign', 'sin', 'sinh', 'sqrt', 'tan', 'tanh', 'trunc', 'clz32' ]);
const likelyNumber = (func, node, plan, reads) => {
  switch (node.type) {
    case 'Literal': return typeof node.value === 'number';
    case 'MemberExpression': {
      if (node.computed) return false;
      // (x.y++ reads through a member porffor makes, named by its property's place)
      const entry = typeFeedback[typeSiteKey(func, node)] ?? typeFeedback[unitOf(func) + ':' + node.property?.start];
      if (!entry || entry[0] !== TYPE_MASK_NUMBER) return false;
      if (entry[1] >= FEEDBACK_MIN_READS) reads.hot = true;
      return true;
    }
    case 'Identifier':
      // a const planned above makes what is computed from it worth planning too
      if (plan.has(node._resolvedVariable?.node)) { reads.hot = true; return true; }
      return node._resolvedVariable?.node?._storageType === TYPES.number;
    case 'UpdateExpression': return node.argument.type === 'MemberExpression' ? likelyNumber(func, node.argument, plan, reads) : true;
    case 'UnaryExpression': return node.operator === '+' || ((node.operator === '-' || node.operator === '~') && likelyNumber(func, node.argument, plan, reads));
    case 'BinaryExpression':
      if (node.operator === '+') return likelyNumber(func, node.left, plan, reads) && likelyNumber(func, node.right, plan, reads);
      if ([ '-', '*', '/', '%', '**', '|', '&', '^', '<<', '>>', '>>>' ].includes(node.operator)) {
        // both looked at, for a hot read on either side
        const l = likelyNumber(func, node.left, plan, reads), r = likelyNumber(func, node.right, plan, reads);
        return l || r || true;
      }
      return false;
    case 'ConditionalExpression': return likelyNumber(func, node.consequent, plan, reads) && likelyNumber(func, node.alternate, plan, reads);
    case 'LogicalExpression': return node.operator !== '&&' && likelyNumber(func, node.left, plan, reads) && likelyNumber(func, node.right, plan, reads);
    case 'CallExpression': {
      const name = node.callee.type === 'Identifier' ? node.callee.name : null;
      if (name?.startsWith('__Math_') && feedbackMath.has(name.slice(7))) { for (const a of node.arguments) likelyNumber(func, a, plan, reads); return true; }
      return false;
    }
  }
  return false;
};
let feedbackLabels = 0;
const feedbackPlan = (func, decl, body) => {
  if (func.generator || func.async || func.usesArguments || decl.generator || decl.async || process.env.PORF_FEEDBACK_NO_CLOSURES && (func.closureOwnLocals || func.closureCaptures)) return null;
  const plan = new Map();
  let refused = false;
  const walk = (node, inside) => {
    if (refused || !node || typeof node !== 'object') return;
    if (Array.isArray(node)) { for (const x of node) walk(x, inside); return; }
    if (typeof node.type !== 'string') return;
    // a closure is generated in both copies (its environment's layout is the function's, made before either)
    if (isFuncType(node.type)) return;
    if (node.type === 'ClassExpression' || node.type === 'ClassDeclaration' || node.type === 'TryStatement' || node.type === 'WithStatement') { refused = true; return; }
    if (node.type === 'Identifier' && node.name === 'arguments') { refused = true; return; }
    const loopState = inside || node.type === 'ForOfStatement' || node.type === 'ForInStatement' || node.type === 'SwitchStatement';
    // a let never written again is a const here
    if (node.type === 'VariableDeclaration' && (node.kind === 'const' || node.kind === 'let') && !inside) {
      for (const x of node.declarations) {
        if (x.id?.type !== 'Identifier' || x.id._boxed || !x.init || (node.kind === 'let' && x.id._writes)) continue;
        // planned for a read seen hot and only ever a number, or arithmetic over such (likely a number: a wrong guess
        // costs the generic copy, never a wrong answer)
        const reads = { hot: false };
        if (!likelyNumber(func, x.init, plan, reads) || !reads.hot) continue;
        const n = ++feedbackLabels;
        plan.set(x.id, { label: 'tf_' + n, shadow: x.id.name + '#tf' + n });
      }
    }
    for (const k in node) {
      if (k[0] === '_' || k === 'loc' || k === 'range' || k === 'parent') continue;
      const child = node[k];
      if (child && typeof child === 'object') walk(child, loopState);
    }
  };
  walk(body, false);
  if (refused || plan.size === 0) return null;

  // kept only where the double is used as one: a const passed on, stored or returned is boxed again at each use, which
  // costs more than its checks saved (birds 4% slower planning every candidate). Its uses counted by what they are:
  // operands of arithmetic and comparisons, Math's arguments, compound assignments, against everything else
  const arith = new Map(), other = new Map();
  const ARITH = new Set([ '-', '*', '/', '%', '**', '+', '<', '<=', '>', '>=', '|', '&', '^', '<<', '>>', '>>>' ]);
  const count = (node, parent, key) => {
    if (!node || typeof node !== 'object') return;
    if (Array.isArray(node)) { for (const x of node) count(x, parent, key); return; }
    if (typeof node.type !== 'string') return;
    if (node.type === 'Identifier') {
      const binding = node._resolvedVariable?.node;
      if (binding && binding !== node && plan.has(binding)) {
        const numeric = (parent?.type === 'BinaryExpression' && ARITH.has(parent.operator)) ||
          (parent?.type === 'UnaryExpression' && (parent.operator === '-' || parent.operator === '+')) ||
          (parent?.type === 'AssignmentExpression' && key === 'right' && parent.operator !== '=') ||
          (parent?.type === 'CallExpression' && key === 'arguments' && parent.callee.type === 'Identifier' && parent.callee.name?.startsWith('__Math_'));
        (numeric ? arith : other).set(binding, ((numeric ? arith : other).get(binding) ?? 0) + 1);
      }
      return;
    }
    for (const k in node) {
      if (k[0] === '_' || k === 'loc' || k === 'range' || k === 'parent') continue;
      const child = node[k];
      if (child && typeof child === 'object') count(child, node, k);
    }
  };
  count(body, null, null);
  for (const binding of [ ...plan.keys() ]) {
    const a = arith.get(binding) ?? 0, o = other.get(binding) ?? 0;
    if (a < 2 || a < o) plan.delete(binding);
  }
  return plan.size === 0 ? null : plan;
};

// inline hit on the receiver's own prototype, for a method's read (obj.m(...), where an own hit is rare: on birds
// seven in ten calls into get_ic were these): the site's first prototype entry (slot + 16: the receiver's shape, the
// holder, the holder's shape << 16 | its slot index, the epoch) when it is data there (epoch -1), the holder is still
// the receiver's prototype (0: Object.prototype) and still of that shape; the same test get_ic makes first. Every load
// is in the program's memory whatever the receiver, so none needs guarding
// A method site's inline entry goes on past its own part (fast + 8): the receiver's shape, the value's and the type's
// offsets in the holder's values, the receiver's prototype word as it was (0: Object.prototype), the holder and the
// holder's shape. Kept by __Porffor_object_icFastProto for data on the receiver's own prototype, a shaped one: the
// receiver still of that shape has no such key of its own, its prototype word says the holder is still its prototype,
// and the holder still of its shape has the key where it was. An empty entry's shape is -1, so the holder is only
// read where the entry is filled
// The same part serves what only the epoch keeps true, with no test of it here (the runtime empties those entries
// when it moves, icBump): data further up the chain (icFastBound), and a key absent from the whole chain, whose
// holder is a stand-in with undefined in its first slot (icFastAbsent). at: where the part is in the entry, 8 behind
// a method's own part, 16 behind a read's two
const icProtoHit = (scope, o, fast, ptr, shape, at = 8) => {
  const holder = Load('u32', fast, at + 12);
  const hit = Bin('&&', T.i32,
    Bin('&&', T.i32, Bin('==', T.u32, Load('u32', fast, at), shape), Bin('==', T.u32, Load('u32', ptr, 8), Load('u32', fast, at + 8))),
    Bin('==', T.u32, Load('u16', holder, 6), Load('u32', fast, at + 16)));
  const values = Load('u32', holder, 12);
  const value = Bin('+', T.u32, values, Load('u16', fast, at + 4));
  const type = Bin('+', T.u32, values, Load('u16', fast, at + 6));
  return [ value, type, hit ];
};
// A read whose key the object may well lack, or have from its prototype: one that is tested (`if (t.sphere)`,
// `o.k ?? d`, `!o.k`, `o.k === undefined`), one destructured (an options object's keys), a constant by its name
// (gl.FLOAT). Its site's inline entry gets the prototype's part behind its two own ones: without it every such read
// that found nothing of the receiver's own called get_ic (birds' tiles, Pixi's draw options: four in ten of the
// reads its sites sent there)
const mayLack = node => {
  if (node?.type === 'MemberExpression' && !node.computed) node._mayLack = true;
  return node;
};
const nullishLiteral = node => (node.type === 'Literal' && node.value === null && node.raw === 'null') ||
  (node.type === 'Identifier' && node.name === 'undefined') || (node.type === 'UnaryExpression' && node.operator === 'void');
// o.k where the program's classes have one or two getters named k: the site's first prototype entry (slot + 16: the
// receiver's shape, the holder, the holder's shape << 16 | its slot index, the epoch) when it is a getter there (-3)
// on the receiver's own prototype, still of that shape, as get_ic tests it; and the getter one of those, by the index
// in its record, called directly; another getter there through its thunk. Without it each read went get_ic, icGetter
// and the thunk
const getterDirect = (scope, o, s, ptr, shape, node, read) => {
  if (globalThis.precompile || process.env.PORF_NO_GETTER_DIRECT || node?.type !== 'MemberExpression' || node.computed || node.property?.type !== 'Identifier') return read;
  if (!definedKeys.has('#get ' + node.property.name)) return read;
  // the functions known yet: a shared reader can be made before the class it reads is
  const candidates = methodFuncs?.['get ' + node.property.name] ?? [];
  const direct = candidates.length <= 2 && candidates.every(m => !hasClosureCaptures(m) && !m.closureAware && !m.selfAware && !m.async && !m.generator);
  const holder = Load('u32', s, 20), at = Load('u32', s, 24), proto = Load('u32', ptr, 8);
  const i = Bin('&', T.u32, at, Const(T.u32, 0xffff));
  const values = Load('u32', holder, 12);
  const getter = Load('u32', Bin('+', T.u32, Bin('+', T.u32, values, Const(T.u32, 8)), Bin('+', T.u32, Bin('*', T.u32, i, Const(T.u32, 8)), Bin('<<', T.u32, Bin('>>', T.u32, i, Const(T.u32, 3)), Const(T.u32, 3)))), 0);
  const entry = Bin('&&', T.i32,
    Bin('&&', T.i32, Bin('==', T.u32, Load('u32', s, 16), shape), Bin('==', T.i32, Load('i32', s, 28), Const(T.i32, -3))),
    Bin('&&', T.i32, Bin('||', T.i32, Bin('==', T.u32, holder, proto), Bin('==', T.u32, proto, Const(T.u32, 0))),
      Bin('==', T.u32, Load('u16', holder, 6), Bin('>>', T.u32, at, Const(T.u32, 16)))));
  // only on a miss: read's own entries come first, and the getter's loads stay off their path
  const fn = getter;
  let call = Call('porf_call0', [ Call('porf_box', [ Convert(T.f64, fn), Const(T.i32, TYPES.function) ], T.jsval), o ], T.jsval);
  if (direct) for (let k = candidates.length - 1; k >= 0; k--) {
    const m = candidates[k];
    m.referenced = true;
    const d = coerceValue(Call(m.index, buildDirectArgs(scope, node, m, [], null, o), m.retType ?? T.jsval), T.jsval);
    call = Select(Bin('==', T.u32, Load('u32', fn, 0), FuncIdx(m.index)), d, call);
  }
  read = Select(Bin('&&', T.i32, entry, Bin('!=', T.u32, fn, Const(T.u32, 0))), call, read);
  return read;
};
// ic keys are bytestrings, passed as their pointer
const icGet = (scope, obj, key, site, inline, method = false, node = null, lack = false) => {
  const { slot, fast } = site;
  if (!inline) return builtinCall(scope, '__Porffor_object_get_ic', [ obj, JvPtr(key), slot ]);
  const o = reuse(scope, coerceValue(obj, T.jsval)), s = slot, f = fast;
  const [ value, type, hit, ptr, shape ] = icHit(scope, o, f);
  let read = builtinCall(scope, '__Porffor_object_get_ic', [ o, JvPtr(key), s ]);
  if (method) {
    read = Select(hit, Box(Load('f64', value, 0), Load('u8', type, 0)), read);
    // the prototype's first: a method is rarely the receiver's own, and a receiver of the entry's shape has none
    const [ pValue, pType, pHit ] = icProtoHit(scope, o, f, ptr, shape);
    icCount(scope, s, 2, hit, pHit, key);
    read = Select(pHit, Box(Load('f64', pValue, 0), Load('u8', pType, 0)), read);
  } else {
    // a second entry (fast + 8), tried where the first missed: a site reading objects of two shapes in turn (birds'
    // perches, made in two places) called get_ic for every read of the one its entry did not hold
    const values = Load('u32', ptr, 12);
    const hit2 = Bin('==', T.u32, Load('u32', f, 8), shape);
    if (lack) {
      const [ pValue, pType, pHit ] = icProtoHit(scope, o, f, ptr, shape, 16);
      icCount(scope, s, 0, Bin('||', T.i32, Bin('||', T.i32, hit, hit2), pHit), null, key);
      read = Select(pHit, Box(Load('f64', pValue, 0), Load('u8', pType, 0)), read);
    } else icCount(scope, s, 0, Bin('||', T.i32, hit, hit2), null, key);
    read = getterDirect(scope, o, s, ptr, shape, node, read);
    read = Select(hit, Box(Load('f64', value, 0), Load('u8', type, 0)),
      Select(hit2, Box(Load('f64', Bin('+', T.u32, values, Load('u16', f, 12)), 0), Load('u8', Bin('+', T.u32, values, Load('u16', f, 14)), 0)), read));
  }
  // PORF_TYPE_PROFILE=1 at compile time (training builds): each site's results recorded by type, keyed by a number
  // that names the site (typeSiteId), so a later build can find what its sites returned
  if (process.env.PORF_TYPE_PROFILE && !globalThis.precompile) {
    const res = reuse(scope, read);
    exprStmt(scope, builtinCall(scope, '__Porffor_typeProfile', [ node ? Const(T.i32, typeSiteId(scope, node)) : s, res ]));
    return res;
  }
  return method || globalThis.precompile ? read : markRead(read, o, JvPtr(key));
};
const icSet = (scope, obj, key, value, site, inline) => {
  const { slot, fast } = site;
  if (!inline) return builtinCall(scope, '__Porffor_object_set_ic', [ obj, JvPtr(key), value, slot, Const(T.i32, scope.strict ? 1 : 0) ]);
  const o = reuse(scope, coerceValue(obj, T.jsval)), s = slot, v = reuse(scope, coerceValue(value, T.jsval));
  const [ valuePtr, typePtr, hit, ptr, shape ] = icHit(scope, o, fast);
  icCount(scope, s, 1, hit, null, key);
  emitIf(scope, hit, () => {
    stmt(scope, Store('f64', valuePtr, 0, JvNum(v)));
    stmt(scope, Store('u8', typePtr, 0, JvType(v)));
    stmt(scope, If(canReferenceCheck(scope, v), [ GcBarrier(JvPtr(o), Const(T.i32, TYPES.object)) ]));
  }, () => {
    const miss = () => exprStmt(scope, builtinCall(scope, '__Porffor_object_set_ic', [ o, JvPtr(key), v, s, Const(T.i32, scope.strict ? 1 : 0) ]));
    if (globalThis.precompile || process.env.PORF_NO_ADD_INLINE) return miss();
    // the site's first add (slot + 16: the shape before, the shape after, the epoch): this.x = x in a constructor,
    // made here as set_ic makes it, where every new object's every field called it
    const size = reuse(scope, Load('u16', ptr, 0));
    const proto = Load('u32', ptr, 8);
    const add = Bin('&&', T.i32,
      Bin('&&', T.i32, Bin('&&', T.i32, Bin('!=', T.u32, ptr, Const(T.u32, 0)), Bin('!=', T.u32, shape, Const(T.u32, 0))),
        Bin('&&', T.i32, Bin('==', T.u32, Load('u32', s, 16), shape), Bin('==', T.i32, Load('i32', s, 24), builtinGlobal('icEpoch', T.i32)))),
      Bin('&&', T.i32, Bin('&&', T.i32, Bin('==', T.i32, Load('u8', ptr, 4), Const(T.i32, 0)), Bin('<', T.u32, size, Load('u16', ptr, 2))),
        Bin('||', T.i32, Bin('==', T.u32, proto, Const(T.u32, 0)), Bin('!=', T.i32, Bin('&', T.i32, Load('u8', proto, 4), Const(T.i32, 16)), Const(T.i32, 0)))));
    emitIf(scope, add, () => {
      const values = reuse(scope, Load('u32', ptr, 12));
      const at8 = Bin('<<', T.u32, Bin('>>', T.u32, size, Const(T.u32, 3)), Const(T.u32, 3));
      stmt(scope, Store('f64', Bin('+', T.u32, Bin('+', T.u32, values, Bin('*', T.u32, size, Const(T.u32, 8))), at8), 8, JvNum(v)));
      stmt(scope, Store('u8', Bin('+', T.u32, Bin('+', T.u32, values, size), Bin('<<', T.u32, at8, Const(T.u32, 3))), 0, JvType(v)));
      stmt(scope, Store('u16', ptr, 0, Bin('+', T.u32, size, Const(T.u32, 1))));
      stmt(scope, Store('u16', ptr, 6, Load('u32', s, 20)));
      stmt(scope, If(canReferenceCheck(scope, v), [ GcBarrier(JvPtr(o), Const(T.i32, TYPES.object)) ]));
    }, miss);
  });
  if (!globalThis.precompile) markStore(curBlock(scope).at(-1), o, JvPtr(key), v);
  return v;
};
// obj[k] through the site's keyed cache (__Porffor_object_get_keyed): its hit read in place, an object of a shape
// the entry for k (an integer from 0, its ones' complement in the entry's first word) holds, else the builtin
const keyedGet = (scope, obj, key, slot) => {
  const s = reuse(scope, slot), o = reuse(scope, coerceValue(obj, T.jsval)), k = reuse(scope, coerceValue(key, T.jsval));
  const num = reuse(scope, Select(Bin('==', T.i32, JvType(k), Const(T.i32, TYPES.number)), JvNum(k), Const(T.f64, -1)));
  const index = reuse(scope, Convert(T.u32, num, CONVERT_CHECKED));
  const ptr = reuse(scope, Select(Bin('==', T.i32, JvType(o), Const(T.i32, TYPES.object)), JvPtr(o), Const(T.u32, 0)));
  const shape = reuse(scope, Select(Bin('!=', T.u32, ptr, Const(T.u32, 0)), Load('u16', ptr, 6), Const(T.u32, 0)));
  const entry = reuse(scope, Bin('+', T.u32, s, Bin('*', T.u32, Bin('&', T.u32, Bin('^', T.u32, index, shape), Const(T.u32, 7)), Const(T.u32, 8))));
  const own = reuse(scope, Load('u32', entry, 4));
  const hit = Bin('&&', T.i32,
    Bin('&&', T.i32, Bin('==', T.f64, num, Convert(T.f64, index)), Bin('<=', T.u32, index, Const(T.u32, 2147483647))),
    Bin('&&', T.i32, Bin('!=', T.u32, shape, Const(T.u32, 0)),
      Bin('&&', T.i32, Bin('==', T.u32, Load('u32', entry, 0), Un('~', T.u32, index)), Bin('==', T.u32, Bin('>>', T.u32, own, Const(T.u32, 16)), shape))));
  // only loaded on a hit
  const i = Bin('&', T.u32, own, Const(T.u32, 0xffff));
  const group = Bin('>>', T.u32, i, Const(T.u32, 3));
  const values = Load('u32', ptr, 12);
  const value = Bin('+', T.u32, values, Bin('+', T.u32, Bin('*', T.u32, i, Const(T.u32, 8)), Bin('*', T.u32, group, Const(T.u32, 8))));
  const type = Bin('+', T.u32, values, Bin('+', T.u32, i, Bin('*', T.u32, group, Const(T.u32, 64))));
  return Select(hit, Box(Load('f64', value, 8), Load('u8', type, 0)), builtinCall(scope, '__Porffor_object_get_keyed', [ o, k, s ]));
};

// top-level code outside loops runs once, so a cache there only costs memory
const runsOnce = scope => scope.topLevel && !scope.loops;
const inLoop = (scope, gen, induction = null) => {
  scope.loops = (scope.loops ?? 0) + 1;
  (scope.inductions ??= []).push(induction);
  try {
    return gen();
  } finally {
    scope.loops--;
    scope.inductions.pop();
  }
};

// Loops over lists of objects ask for the objects ahead (porf_arr_prefetch): for-of over an array, and
// `const p = list[i]` in the body of the for loop that counts i up. This many elements ahead: enough for a short
// body to have the memory by then, and what a long body has asked for stays in the cache that long.
// PORF_NO_PREFETCH=1 at compile time leaves them out
const PREFETCH_AHEAD = 8;
const prefetches = () => !globalThis.precompile && process.env.PORF_NO_PREFETCH == null;
// only in a list whose element here is not a number: a list of numbers has nothing to ask for, and its loop is the
// kind a test and a load an element would slow (for-of over 1.2M numbers: 1.3 ms a pass, 2.2 with them)
const prefetchAhead = (scope, element, ptr, idx) =>
  emitIf(scope, Bin('!=', T.i32, JvType(element), Const(T.i32, TYPES.number)), () => stmt(scope, ArrPrefetch(ptr, idx)));
const inductionOf = decl => {
  const u = decl.update;
  if (u?.type === 'UpdateExpression' && u.operator === '++' && u.argument.type === 'Identifier') return u.argument.name;
  if (u?.type === 'AssignmentExpression' && u.operator === '+=' && u.left.type === 'Identifier' && u.right.type === 'Literal' && u.right.value === 1) return u.left.name;
  return null;
};

// per-site inline cache: 20 words then the key's hash (see __Porffor_object_get_ic), then where the site's inline
// entry is (a u16: its place in 8-byte steps, 0xfff for none, 0x4000 for a read, which has two entries, and 0x8000
// for a method's read, whose entry has the prototype's part too), the site's number in its chunk, and a count the
// runtime keeps (__Porffor_object_icFast). A chunk is 256 sites, then their inline entries: those are all the inline
// code reads, 8 bytes a store's site, 16 a read's, 32 a method's read, 40 a read's whose key may be lacking (both
// marks: its two own entries, then the prototype's part), side by side, where the sites themselves are 88 bytes
// apart. An entry starts as -1s (no shape)
const IC_SLOT = 88, IC_SITES = 256 * IC_SLOT;
const icSite = (scope, fastBytes = 0) => {
  const unit = unitOf(scope);
  const ic = icSites[unit] ??= { site: 0, chunk: null, fast: 0, chunks: [] };
  const index = ic.site++ % 256;
  if (index === 0) {
    ic.chunk = dataSeg(unit, `#ic:${unit}:${ic.site}`, new Array(IC_SITES).fill(0));
    ic.fast = 0;
    ic.chunks.push(ic.chunk);
  }

  const bytes = data[ic.chunk], at = index * IC_SLOT;
  const place = fastBytes === 0 ? 0xfff : (ic.fast / 8) | (fastBytes === 40 ? 0xc000 : fastBytes === 32 ? 0x8000 : fastBytes === 16 ? 0x4000 : 0);
  bytes[at + 84] = place & 0xff;
  bytes[at + 85] = place >> 8;
  bytes[at + 86] = index;
  const chunk = DataRef(ic.chunk);
  const site = { slot: index === 0 ? chunk : Bin('+', T.i32, chunk, Const(T.i32, at)), fast: fastBytes === 0 ? null : Bin('+', T.i32, chunk, Const(T.i32, IC_SITES + ic.fast)) };
  for (let k = 0; k < fastBytes; k++) bytes.push(0xff);
  ic.fast += fastBytes;
  return site;
};
// a site with no inline entry (a literal's shape, a keyed read's entries)
const icSlot = scope => icSite(scope).slot;
// A keyed read's site. In the dispatch every o[k] outside a loop shares, the caller's: with one site for them all (birds
// has 31,853 such reads) its 8 entries held whatever the last few callers read, and every read went on to the shared
// table or to the key's hash and the shape's find
const keyedSite = scope => scope.ast?._siteParam ? Local('#site', T.i32) : icSlot(scope);
// code that runs once shares one site a unit: its reads do not come back
let onceSites = new Map();
const onceSite = scope => {
  const unit = unitOf(scope);
  if (!onceSites.has(unit)) onceSites.set(unit, icSlot(scope));
  return onceSites.get(unit);
};

let memberDemands, globalDemands;
// values that can be the global object: globalThis, this, a param such as (function (global) {})(this)
// alias chains can loop (var a = a)
const mayBeGlobal = (node, depth = 0) => node?.type === 'ThisExpression' || node?.name === 'globalThis' || !!node?._resolvedVariable?.node._param ||
  (node?.type === 'Identifier' && depth < 8 && mayBeGlobal(node._resolvedVariable?.node._declarator?.init, depth + 1));

// precompiled builtins keep theirs, demanded once they are included
const demandMemberRead = (scope, decl) => {
  const propName = decl.computed
    ? (decl.property.type === 'Literal' && typeof decl.property.value === 'string' ? decl.property.value
      : decl.property.name?.startsWith('__Symbol_') ? decl.property.name.slice(2) : null)
    : decl.property.name;
  if (!propName || propName === '__proto__') return null;
  if (globalThis.precompile) (scope.memberReads ??= new Set()).add(propName);
    else memberDemands.add(propName);
  if (!globalThis.precompile && !propName.startsWith('__') && mayBeGlobal(decl.object)) globalDemands.add(propName);
  return propName;
};

// %Iterator.prototype% members are only included for reads on possible iterators
let iteratorDemands;
const mayBeIterator = known => known == null || known === TYPES.proxy || iteratorProtoTypes.includes(known);

const primObjAlias = {
  [TYPES.boolean]: TYPES.booleanobject,
  [TYPES.number]: TYPES.numberobject,
  [TYPES.string]: TYPES.stringobject,
  [TYPES.bytestring]: TYPES.stringobject
};

const resolveMemberDemands = scope => {
  // builtin iterators are iterated generically without member reads, generators only by helpers or a reachable prototype
  for (const t of [ TYPES.__porffor_generator, TYPES.__porffor_asyncgenerator, ...ITERATOR_TYPES ]) {
    const getter = '#get_' + TYPE_NAMES[t] + '_prototype';
    if (!usedTypes.has(t) || !(getter in builtinFuncs)) continue;
    if (t === TYPES.__porffor_asyncgenerator) {
      if (funcIndex[getter] != null) fullPrototypes.add(getter);
      continue;
    }
    if (t === TYPES.__porffor_generator && funcIndex['__Porffor_iterator_direct'] == null && funcIndex[getter] == null) continue;

    fullPrototypes.add(getter);
    includeBuiltin(scope, getter);
    includeBuiltin(scope, '__Iterator_prototype_Symbol_iterator');
  }

  // globals read off a materialized globalThis
  if (funcIndex['#get_globalThis'] != null) for (const propName of globalDemands) {
    if (('#get_' + propName) in builtinFuncs) includeBuiltin(scope, '#get_' + propName);
      else if (propName in builtinFuncs) includeBuiltin(scope, propName);
  }

  for (const propName of memberDemands) {
    for (const x of builtinStaticFuncs.get(propName) ?? []) {
      if (funcIndex['#get_' + x.slice(2, x.indexOf('_', 2))] != null) includeBuiltin(scope, x);
    }

    const getterOnly = propName === 'constructor';
    for (const x of getterOnly ? builtinPrototypeObjectGetters.values() : [ ...(builtinPrototypeFuncs.get(propName) ?? []), ...(builtinPrototypeGetters.get(propName) ?? []) ]) {
      const tn = getterOnly ? x.slice(7, -'_prototype'.length) : protoOwnerOf(x);
      if (getterOnly && tn === 'TypedArray') continue;

      // any object can inherit from %Iterator.prototype%
      if (tn === 'Iterator' && !getterOnly && !iteratorDemands.has(propName)) continue;
      const used = (inheritedProtoTypes[tn] ?? protoOwnerTypes(tn)).filter(t => usesAnyType([ t, primObjAlias[t] ]) || (t === TYPES.string && usedTypes.has(TYPES.bytestring)));
      if (used.length === 0) continue;
      includeBuiltin(scope, x);
      if (!getterOnly) {
        const getter = '#get___' + tn + '_prototype';
        if (getter in builtinFuncs) includeBuiltin(scope, getter);

        if (tn === 'TypedArray') for (const t of used) includeBuiltin(scope, '#get___' + TYPE_NAMES[t] + '_prototype');
      }
    }

    // error instances inherit name, message and Error.prototype methods through their own prototype
    if (propName === 'name' || propName === 'message' || propName === 'constructor' || (builtinPrototypeFuncs.get(propName) ?? []).some(x => protoOwnerOf(x) === 'Error')) {
      for (const t of ERROR_TYPES) {
        if (!usedTypes.has(t)) continue;
        includeBuiltin(scope, '#get___Error_prototype');
        includeBuiltin(scope, '#get___' + TYPE_NAMES[t] + '_prototype');
        if (propName === 'constructor') includeBuiltin(scope, TYPE_NAMES[t]);
      }
    }

    // accessors on included prototypes are reachable by generic gets, eg flags read by RegExp.prototype.flags
    for (const x of builtinPrototypeGetters.get(propName) ?? []) {
      if (funcIndex['#get___' + protoOwnerOf(x) + '_prototype'] != null) includeBuiltin(scope, x);
    }

    const shared = '__TypedArray_' + propName;
    if (shared in builtinFuncs && TYPED_ARRAY_TYPES.some(t => TYPE_NAMES[t] in funcIndex)) includeBuiltin(scope, shared);
  }
};

let icSites, templateSites;

// the literal x.k reads when x is a const object literal never written or escaping
const constMember = decl => {
  if (decl.computed || decl.object.type !== 'Identifier' || decl.object._tdz || decl.object._withs) return null;
  const node = decl.object._resolvedVariable?.node;
  if (!node || node._objEscapes || !node._constObj || decl.object._resolvedVariable.kind !== 'const') return null;
  return node._constObj.get(decl.property.name) ?? null;
};

const generateMember = (scope, decl, objValue = null) => {
  if (!objValue) {
    const lit = constMember(decl);
    if (lit) {
      // tdz still throws
      if (decl.object._tdzCheck) exprStmt(scope, generate(scope, decl.object));
      return generate(scope, lit);
    }
  }
  const demanded = globalThis.precompile ? null : demandMemberRead(scope, decl);
  if (decl.object.type === 'Super') return generateSuperMember(scope, decl);

  // obj[key] in a for..in over obj reads the loop's slot while obj keeps the shape the loop walks
  const slot = scope.forInSlot;
  if (slot && !objValue && decl.computed && !decl.optional && decl.object.type === 'Identifier' && decl.property.type === 'Identifier' &&
    decl.object.name === slot.obj && decl.property.name === slot.key.name) {
    const obj = reuse(scope, generate(scope, decl.object)), key = reuse(scope, generate(scope, decl.property));
    if (nType(obj) === T.jsval && nType(key) === T.jsval) {
      const and = (...xs) => xs.reduce((a, b) => Bin('&&', T.i32, a, b));
      const out = tmp(scope, T.jsval);
      emitIf(scope, and(
        Bin('==', T.i32, JvType(obj), Const(T.i32, TYPES.object)),
        Bin('==', T.u32, JvPtr(obj), slot.objPtr),
        Bin('==', T.u32, Load('u16', slot.objPtr, 6), slot.shape),
        ...(decl.property._resolvedVariable?.node === slot.key && decl.property._resolvedVariable.kind !== 'var' && !slot.key._writes ? [] : [
          Bin('==', T.u32, JvPtr(key), Load('u32', slot.pointer, 4)),
          Bin('==', T.i32, JvType(key), Load('u8', slot.pointer, 9))
        ]),
        Bin('==', T.i32, Bin('&', T.i32, Load('u8', slot.pointer, 8), Const(T.i32, 0b0001)), Const(T.i32, 0))),
        () => assign(scope, out, builtinCall(scope, '__Porffor_object_slotValue', [ obj, slot.counter ], T.jsval)),
        () => {
          scope.forInSlot = null;
          assign(scope, out, coerceValue(generateMember(scope, decl), T.jsval));
          scope.forInSlot = slot;
        });
      return out;
    }
  }
  // builtins unless reassigned via globalThis
  const globalName = decl.object.name === 'globalThis' && !decl.computed && decl.property.name;
  if (globalName && !globalName.startsWith('__') && globalName !== 'null' && globalName !== 'TypedArray' && !(globalName in globals)) {
    const v = builtinVars[globalName];
    if (v) return typeof v === 'function' ? v(scope, irBuiltinHelpers(scope, globalName, {})) : v;
    if (globalName in builtinFuncs) return materializeFunctionValue(scope, includeBuiltin(scope, globalName));
  }
  const closureSlot = decl._closureSlot;
  if (closureSlot != null) {
    const pointer = JvPtr(reuse(scope, objValue ?? generate(scope, decl.object)));
    if (closureSlot === 0) return valOf(Load('u32', pointer, 0), TYPES.__porffor_closureenv);
    return Box(Load('f64', pointer, 8 + (closureSlot - 1) * 16), Load('u8', pointer, 16 + (closureSlot - 1) * 16));
  }

  const object = decl.object;
  const property = getProperty(decl);

  let objectValue = objValue;
  if (!objectValue) {
    doNotMarkFuncRef = true;
    objectValue = generate(scope, object); // generate first so getNodeType sees the inferred type
    doNotMarkFuncRef = false;
  }

  const type = getNodeType(scope, object);
  const known = knownType(scope, type);
  // reads in builtins of unknown objects can reach any prototype
  if (globalThis.precompile && (known == null || known === TYPES.object)) demandMemberRead(scope, decl);
  if (demanded && mayBeIterator(known)) iteratorDemands.add(demanded);
  const propertyType = getNodeType(scope, property);
  const propertyKnown = knownType(scope, propertyType);
  const objectKnownValue = knownValue(object);

  const obj = reuse(scope, objectValue);

  // a?.b / a?.[b] : a nullish base short-circuits the whole chain to undefined
  if (decl.optional) {
    emitIf(scope, nullish(scope, obj, known), () => {
      assign(scope, scope.chainRes, valUndefined());
      stmt(scope, Break(scope.chainLabel));
    });
  }

  if (decl.property.type === 'PrivateIdentifier') return privateGet(scope, decl.property, obj);

  const key = generate(scope, property);
  const prop = reuseKey(scope, key) ?? reuse(scope, key);

  // builtin prototype getters dispatch to __X_prototype_NAME$get by the object's runtime type
  let extraBC = [];
  if (builtinPrototypeGets.includes(decl.property.name)) {
    const bc = [];
    const cands = builtinPrototypeGetters.get(decl.property.name) ?? [];
    for (const x of cands) {
      const types = protoOwnerTypes(protoOwnerOf(x));
      if (types.length === 0) continue;

      const getter = includeBuiltin(scope, x);
      const callGetter = recv => Call(getter.index, buildDirectArgs(scope, decl, getter, [], null, recv), getter.retType ?? T.jsval);

      if (types.includes(known)) return callGetter(obj);
      bc.push([ types, () => callGetter(obj) ]);
    }

    if (known == null) extraBC = bc;
  }

  const hash = ctHash(decl);

  // ta.BYTES_PER_ELEMENT (Pixi asks an index buffer's on every draw): the generic read walks to the type's prototype
  // by name each time, as a typed array is no object the property cache knows. Here the size by the type, while the
  // typed array is as it was made (see plainElementSize)
  if (!decl.computed && decl.property.name === 'BYTES_PER_ELEMENT' && !globalThis.precompile && (known == null || TYPED_ARRAY_TYPES.includes(known))) {
    extraBC = [ ...extraBC, [ TYPED_ARRAY_TYPES, () => {
      const size = reuse(scope, builtinCall(scope, '__Porffor_typedArray_plainElementSize', [ obj ]));
      const res = tmp(scope, T.jsval);
      emitIf(scope, Bin('!=', T.i32, size, Const(T.i32, 0)),
        () => assign(scope, res, Box(Convert(T.f64, size), Const(T.i32, TYPES.number))),
        () => assign(scope, res, genericMemberGet()));
      return res;
    } ] ];
  }

  const genericMemberGet = () => {
    const key = nType(prop) === T.jsval ? prop : valNumber(prop);
    if (hash == null) {
      // a key that can be an integer (records keyed by ids) through the site's keyed cache, its hit read in place; a
      // key known to be a string through the same cache, in the runtime (get_keyed keeps strings that are never freed)
      if (Prefs.ic && !runsOnce(scope) && (known == null || known === TYPES.object)) {
        if (propertyKnown == null || propertyKnown === TYPES.number) return keyedGet(scope, obj, key, keyedSite(scope));
        if ((propertyKnown === TYPES.bytestring || propertyKnown === TYPES.string) && nType(prop) === T.jsval)
          return builtinCall(scope, '__Porffor_object_get_keyed', [ obj, key, keyedSite(scope) ]);
      }
      return builtinCall(scope, '__Porffor_object_get', [ obj, key ]);
    }

    if (Prefs.ic && !runsOnce(scope) && (known == null || known === TYPES.object)) {
      const lack = !decl._methodRead && !globalThis.precompile && (decl._mayLack || (!decl.computed && /^[A-Z][A-Z0-9_]+$/.test(decl.property.name ?? '')));
      return icGet(scope, obj, key, icSite(scope, decl._methodRead ? 32 : lack ? 40 : 16), true, decl._methodRead, decl, lack);
    }

    return builtinCall(scope, '__Porffor_object_get_withHash', [ obj, key, Const(T.i32, hash) ]);
  };

  const genericMemberGetBC = [
    ...extraBC,
    [ 'default', () => genericMemberGet() ]
  ];

  // -d: nullish errors include the property name
  if (Prefs.d) genericMemberGetBC.unshift(
    [ TYPES.undefined, () => internalThrow(scope, 'TypeError', propertyErrorMessage('read', 'undefined', decl)) ],
    [ TYPES.object, () => {
      emitIf(scope, Bin('==', T.i32, JvPtr(obj), Const(T.u32, 0)), () => internalThrow(scope, 'TypeError', propertyErrorMessage('read', 'null', decl)));
      return genericMemberGet();
    } ]);

  const lengthMemberGet = () => {
    const lengthVal = () => Box(Convert(T.f64, known != null && !TYPED_ARRAY_TYPES.includes(known) ? LenGet(JvPtr(obj)) : typedArrayLength(scope, obj)), Const(T.i32, TYPES.number));
    const arrayLengthVal = () => Box(Convert(T.f64, Load('u32', JvPtr(obj), 0)), Const(T.i32, TYPES.number));
    if (known === TYPES.array) return arrayLengthVal();
    if (Prefs.fastLength || (known != null && (known & TYPE_FLAGS.length) !== 0)) return lengthVal();
    if (known != null) return genericMemberGet();

    const res = tmp(scope, T.jsval);
    // arrays inline, the rest through one shared dispatch
    const shared = !globalThis.precompile && !Prefs.d && !decl._sharedDispatch ? sharedFunc('((o) => o.length)') : null;
    // every length-flagged type (arrays, strings, typed arrays) keeps its length in its first word: -1 for a typed
    // array that works it out (PORF_NO_LENGTH_FLAG)
    const flagged = shared && !process.env.PORF_NO_LENGTH_FLAG;
    const readShared = () => {
      const other = () => assign(scope, res, Call(shared.index, [ coerceValue(obj, T.jsval) ], shared.retType));
      // v.length(): a method of the object's class, through the site's own cache as any other name
      if (!decl._methodRead) return other();
      emitIf(scope, Bin('==', T.i32, JvType(obj), Const(T.i32, TYPES.object)), () => assign(scope, res, genericMemberGet()), other);
    };
    emitIf(scope, flagged
      ? Bin('&&', T.i32, Bin('!=', T.i32, Bin('&', T.i32, JvType(obj), Const(T.i32, TYPE_FLAGS.length)), Const(T.i32, 0)),
        Bin('!=', T.i32, Load('i32', JvPtr(obj), 0), Const(T.i32, -1)))
      : Bin('==', T.i32, JvType(obj), Const(T.i32, TYPES.array)),
      () => assign(scope, res, flagged ? Box(Convert(T.f64, Load('u32', JvPtr(obj), 0)), Const(T.i32, TYPES.number)) : arrayLengthVal()),
      () => shared ? readShared()
        : emitIf(scope, Bin('!=', T.i32, Bin('&', T.i32, JvType(obj), Const(T.i32, TYPE_FLAGS.length)), Const(T.i32, 0)),
          () => assign(scope, res, lengthVal()),
          () => assign(scope, res, genericMemberGet())));
    return res;
  };

  const indexedMemberGetBC = [
    [ TYPES.array, () => {
      const { idx, valid } = denseArrayIndexKey(scope, prop);
      const res = tmp(scope, T.jsval);
      emitIf(scope, valid,
        () => {
          const ptr = reuse(scope, JvPtr(obj));
          assign(scope, res, arrayIndexGet(scope, ptr, idx));
          if (decl._prefetch) prefetchAhead(scope, res, ptr, Bin('+', T.u32, idx, Const(T.u32, PREFETCH_AHEAD)));
        },
        () => assign(scope, res, genericMemberGet()));
      if (known === TYPES.array) markIndexed(scope, obj, prop, res, null, false, decl._prefetch);
      return res;
    } ],
    [ [ TYPES.string, TYPES.bytestring ], () => builtinCall(scope, '__Porffor_string_get', [ obj, prop ]) ],
    // unknown receivers inline every typed array of numbers, the BigInt ones share one call
    ...(sharesTypedArrays(scope, known) ? [
      ...numberTypedArrays.map(t => [ t, () => typedArrayGet(scope, obj, prop, t, decl._elementAs) ]),
      [ TYPED_ARRAY_TYPES.filter(t => !numberTypedArrays.includes(t)), () => builtinCall(scope, '__Porffor_typedArray_getIndex', [ obj, prop ]) ]
    ] : TYPED_ARRAY_TYPES.map(t => [ t, () => typedArrayGet(scope, obj, prop, t, decl._elementAs, known === t) ])),
    ...genericMemberGetBC
  ];

  if (!decl.optional && objectKnownValue === null)
    return internalThrow(scope, 'TypeError', propertyErrorMessage('read', 'null', decl));

  if (!decl.computed && decl.property.name === 'length') return lengthMemberGet();

  // unknown receivers share one dispatch: array reads stay inline except in code that runs once, string reads in loops
  if (decl.computed && known == null && (propertyKnown == null || propertyKnown === TYPES.number) && !globalThis.precompile && !Prefs.d && !decl._sharedDispatch) {
    const func = sharedFunc('((o, k) => o[k])', true, true);
    if (runsOnce(scope)) return Call(func.index, [ obj, coerceValue(prop, T.jsval), onceSite(scope) ], func.retType);

    const o = reuse(scope, coerceValue(obj, T.jsval)), k = reuse(scope, coerceValue(prop, T.jsval));
    const res = tmp(scope, T.jsval);
    const site = reuse(scope, icSlot(scope));
    const shared = () => assign(scope, res, Call(func.index, [ o, k, site ], func.retType));
    const t = reuse(scope, JvType(o));
    const rest = !scope.loops ? shared : () => emitIf(scope, Bin('&&', T.i32, Bin('==', T.i32, Bin('|', T.i32, t, Const(T.i32, 0b10000000)), Const(T.i32, TYPES.bytestring)), JvIsNum(k)),
      () => assign(scope, res, builtinCall(scope, '__Porffor_string_get', [ o, k ])), shared);
    emitIf(scope, Bin('&&', T.i32, Bin('==', T.i32, t, Const(T.i32, TYPES.array)), JvIsNum(k)), () => {
      const { idx, valid } = denseArrayIndexKey(scope, k);
      emitIf(scope, valid, () => {
        const ptr = reuse(scope, JvPtr(o));
        assign(scope, res, arrayIndexGet(scope, ptr, idx));
        if (decl._prefetch) prefetchAhead(scope, res, ptr, Bin('+', T.u32, idx, Const(T.u32, PREFETCH_AHEAD)));
      }, shared);
    }, scope.cold ? shared : () => emitIf(scope, Bin('&&', T.i32, isPlainTypedArray(t), JvIsNum(k)), () => assign(scope, res, typedArrayGetAny(scope, o, k, t)), rest));
    markIndexed(scope, o, k, res, null, true, decl._prefetch);
    return res;
  }
  if (decl.computed) return typeSwitch(scope, prop, propertyKnown, {
    [TYPES.number]: () => typeSwitch(scope, obj, known, indexedMemberGetBC),
    default: () => typeSwitch(scope, obj, known, genericMemberGetBC)
  });

  return typeSwitch(scope, obj, known, genericMemberGetBC);
};

const generateAwait = (scope, decl) =>
  awaitValue(scope, generate(scope, decl.argument));

const bindClassFieldInitializer = (node, owner, currentArrow = null, root = node) => {
  if (!node || typeof node !== 'object') return;

  if (node.type === 'Identifier') {
    // captures of bindings declared inside the initializer stay within it
    if (node._closureFunc && !(node._closureFunc.start >= root.start && node._closureFunc.end <= root.end)) owner._closurePassThrough = true;
    if (node._perIteration) owner._captures = { ...owner._captures, [node.name]: node._perIteration };
    return;
  }

  if (node.type === 'ThisExpression') {
    if (!currentArrow) return;
    node._closureThisFunc = owner;
    currentArrow._capturesThis = owner;
    owner._capturedThis = true;

    let cursor = currentArrow?._parentFunc;
    while (cursor && cursor !== owner) {
      cursor._closurePassThrough = true;
      cursor = cursor._parentFunc;
    }
    return;
  }

  if (node.type === 'ArrowFunctionExpression') {
    currentArrow = node;
  } else if (node.type === 'FunctionDeclaration' || node.type === 'FunctionExpression') {
    return;
  } else if (node.type === 'ClassDeclaration' || node.type === 'ClassExpression') {
    // decorators, heritage, computed keys and static elements run where the class is evaluated
    for (const x of [ ...node.decorators, node.superClass, ...node.body.body.flatMap(x => [ ...x.decorators ?? [], x.computed ? x.key : null, x.static ? x.value : x.type === 'StaticBlock' ? x.body : null ]) ])
      bindClassFieldInitializer(x, owner, currentArrow, root);
    return;
  }

  if (node._evalParsed) bindClassFieldInitializer(node._evalParsed, owner, currentArrow, root);
  if (node._home) bindClassFieldInitializer(node._home, owner, currentArrow, root);

  for (const key in node) {
    if (key[0] === '_') continue;

    const value = node[key];
    if (value == null || typeof value !== 'object') continue;

    if (Array.isArray(value)) {
      for (const item of value) bindClassFieldInitializer(item, owner, currentArrow, root);
      continue;
    }

    if (value.type) {
      bindClassFieldInitializer(value, owner, currentArrow, root);
    }
  }
};

const classHasDefinitionSideEffects = decl => {
  if (decl.superClass || decl.decorators.length > 0) return true;

  for (const x of decl.body.body) {
    if (x.type === 'StaticBlock') return true;
    if (x.computed || x.decorators.length > 0) return true;
    if ((x.type === 'PropertyDefinition' || x.type === 'AccessorProperty') && x.static && x.value) return true;
  }

  return false;
};

const classSuperExpr = () => ({
  type: 'CallExpression',
  callee: { type: 'Identifier', name: '__Porffor_object_getPrototype' },
  arguments: [
    { type: 'Identifier', name: '#callee' }
  ]
});

const declareClass = (scope, decl) => {
  const expr = decl.type === 'ClassExpression';
  const name = decl.id.name;
  const body = decl.body.body;
  const root = { type: 'Identifier', name };

  const constructor = body.find(x => x.kind === 'constructor')?.value;
  const constructorDecl = {
    ...(constructor ?? (decl.superClass ? {
      type: 'FunctionExpression',
      params: [ { type: 'RestElement', argument: { type: 'Identifier', name: 'args' } } ],
      body: {
        type: 'ExpressionStatement',
        expression: {
          type: 'CallExpression',
          callee: { type: 'Super', _this: { type: 'ThisExpression', _noGlobalThis: true } },
          arguments: [ { type: 'SpreadElement', argument: { type: 'Identifier', name: 'args' } } ]
        }
      }
    } : {
      type: 'FunctionExpression',
      params: [],
      body: { type: 'BlockStatement', body: [] }
    })),
    id: root,
    strict: true,
    type: (!expr || decl._porfDefaultName) ? 'FunctionDeclaration' : 'FunctionExpression',
    _selfAware: !!decl.superClass,
    _onlyConstr: true,
    _subclass: !!decl.superClass,
    _superClassExpr: decl.superClass ? classSuperExpr() : null,
    _baseClassFieldInit: !decl.superClass && body.some(x => ((x.type === 'PropertyDefinition' || x.type === 'AccessorProperty') && !x.static) || x.decorators.length > 0),
    _noFuncIndex: !expr && decl.decorators.length > 0 && decl._variable.scope.type === 'Program',
    // a module's class is its unit's, not main's: in main, every constructor in the program was compiled again on
    // every build
    _unit: decl._unit ?? decl._hoistedUnit,
    ...(constructor ? { _closureSource: constructor } : {})
  };

  for (const x of body) {
    if ((x.type === 'PropertyDefinition' || x.type === 'AccessorProperty') && !x.static && x.value) {
      bindClassFieldInitializer(x.value, constructorDecl);
    }
  }
  for (const name in decl._privates) {
    const x = decl._privates[name];
    if (x.ctorMap) bindClassFieldInitializer(x.ctorMap, constructorDecl);
    if (x.ctorFn) bindClassFieldInitializer(x.ctorFn, constructorDecl);
  }
  // classes in loops snapshot their private names and decorations like a loop's lets
  if (decl._inLoop) {
    const captures = constructorDecl._captures = { ...constructorDecl._captures };
    for (const x of [ ...Object.values(decl._privates).flatMap(x => x.fn ? [ x.map, x.fn ] : [ x.map ]), decl._decorations ]) {
      if (x?._variable && x._variable.scope.type !== 'Program') captures[x.name] = { func: x._variable.func, kind: 'let', node: x, perIteration: true };
    }
  }
  if (decl._decorationsCtor) bindClassFieldInitializer(decl._decorationsCtor, constructorDecl);

  const [ func ] = generateFunc(scope, constructorDecl);
  if (expr && name.includes('#')) func.jsName = name.split('#')[0];
  if (!expr && !constructorDecl._noFuncIndex) bindNamedFunction(scope, name, func);
  func.knownThisSlots = getKnownThisSlots(decl);
  decl._porfforFunc = func;
  return decl._classFunc = func;
};

const generateClass = (scope, decl) => {
  const expr = decl.type === 'ClassExpression';
  if (!expr && !classHasDefinitionSideEffects(decl) && (decl._refs ?? 0) === 0) {
    return valUndefined();
  }

  if (!decl.id) decl.id = { type: 'Identifier', name: anonymousName(decl) };
  const name = decl.id.name;
  const body = decl.body.body;
  const root = { type: 'Identifier', name };
  const decorated = decl.decorators.length > 0 || body.some(x => x.decorators.length > 0);

  const privates = Object.values(decl._privates);

  // the constructor may read the home and private bindings, a class expression's is generated as it is declared
  const bindings = privates.flatMap(x => x.fn ? [ x.map, x.fn ] : [ x.map ]);
  if (decl._home._refs) bindings.push(decl._home);
  if (decl._decorations) bindings.push(decl._decorations);
  for (const x of bindings) allocVar(scope, x.name, x._variable.func.type === 'Program');
  const func = decl._classFunc ?? declareClass(scope, decl);
  func.generate?.();

  // a class in static code keeps the outer class's this
  const outerThis = scope.overrideThis;
  const thisNode = () => ({ type: 'ThisExpression', _noGlobalThis: true });
  const named = (x, i = null) => {
    const node = { type: 'Identifier', name: x[N_A] };
    return i == null ? node : memberNode(node, { type: 'Literal', value: i }, true);
  };

  // [ receiver, decorator ] pairs in order, outside the class's this
  const evalDecorators = list => {
    const overrideThis = scope.overrideThis;
    scope.overrideThis = outerThis;
    const elements = list.flatMap(({ expression: x, _parenthesized }) => {
      if (x.type !== 'MemberExpression' || _parenthesized) return [ DEFAULT_VALUE, named(reuseNamed(scope, generate(scope, x))) ];
      const object = reuseNamed(scope, generate(scope, x.object.type === 'Super' ? thisNode() : x.object));
      return [ named(object), named(reuseNamed(scope, generate(scope, x.object.type === 'Super' ? x : { ...x, object: named(object) }))) ];
    });
    const out = reuseNamed(scope, generate(scope, { type: 'ArrayExpression', elements }));
    scope.overrideThis = overrideThis;
    return out;
  };
  const classDecorators = decl.decorators.length > 0 ? evalDecorators(decl.decorators) : null;
  // the binding holds the decorated class, boxed in loops
  if (classDecorators && !expr && decl._variable.scope.type === 'Program') allocVar(scope, name, true);
  if (decl._boxed) generateVarDstr(scope, 'let', decl.id, { type: 'ObjectExpression', properties: [] }, undefined, scope.topLevel);

  // before the class so loops snapshot them, decorations are filled in later
  for (const x of privates) writeBinding(scope, x.map, builtinCall(scope, '__Porffor_private_new', []), TYPES.symbol);
  if (decl._decorations) writeBinding(scope, decl._decorations, generate(scope, { type: 'ArrayExpression', elements: [] }));
  const classRoot = reuseNamed(scope, decl._inLoop ? materializeFunctionExpr(scope, func) : materializeFunctionValue(scope, func));
  const rootIdent = { type: 'Identifier', name: classRoot[N_A] };
  // a binding written elsewhere holds the class like a var, in loops before methods snapshot it
  const bindClass = value => {
    allocVar(scope, name, scope.topLevel);
    setLocalWithType(scope, name, scope.topLevel, value, false, TYPES.function);
    if (scope.closureOwnLocals?.[name]) mirrorToClosureEnv(scope, name);
  };
  const bindsClass = decl._writes && !classDecorators && !expr && !decl._boxed;
  if (bindsClass && decl._inLoop) bindClass(classRoot);

  const classProto = reuse(scope, generate(scope, getObjProp(rootIdent, 'prototype')));
  // static elements already see the class binding
  if (!expr && scope.closureOwnLocals?.[name]) mirrorToClosureEnv(scope, name);

  if (decl._home._refs) writeBinding(scope, decl._home, classRoot, TYPES.function);

  // wire constructor + prototype chains to the superclass, null superclass included
  let sup = null;
  if (decl.superClass) {
    sup = reuseNamed(scope, generate(scope, decl.superClass));
    const supIdent = { type: 'Identifier', name: sup[N_A] };

    emitIf(scope, Bin('&&', T.i32, Bin('==', T.i32, JvType(sup), Const(T.i32, TYPES.object)), Un('!', T.i32, JvTruthy(sup))),
      () => exprStmt(scope, builtinCall(scope, '__Porffor_object_setPrototype', [ classProto, valNull() ])),
      () => {
        emitIf(scope, JvFalsy(builtinCall(scope, '__ecma262_IsConstructor', [ sup ])),
          () => internalThrow(scope, 'TypeError', 'Class extends value is not a constructor or null'));
        const supProto = reuse(scope, generate(scope, getObjProp(supIdent, 'prototype')));
        emitIf(scope, JvFalsy(builtinCall(scope, '__Porffor_object_isObjectOrNull', [ supProto ])),
          () => internalThrow(scope, 'TypeError', 'Class extends value does not have a valid prototype'));
        exprStmt(scope, builtinCall(scope, '__Porffor_object_setPrototype', [ classRoot, sup ]));
        exprStmt(scope, builtinCall(scope, '__Porffor_object_setPrototype', [ classProto, supProto ]));
      });
  }

  exprStmt(scope, builtinCall(scope, '__Porffor_object_define', [ classRoot, makeString(scope, 'prototype'), classProto, Const(T.i32, 0) ]));

  const metadata = decorated ? reuse(scope, builtinCall(scope, '__Porffor_decorate_metadata', [ sup ?? valUndefined() ])) : null;

  // `this` in the (static) class body refers to the class itself
  scope.overrideThis = rootIdent;

  const elementValue = (x, value) => {
    if (x.type === 'MethodDefinition') { value._method = true; value._noGlobalThis = true; value._ownerClass = decl.body; value._ownerStatic = !!x.static; }
    if (!isFuncType(value.type)) return value;

    const name = x.key.type === 'PrivateIdentifier' ? '#' + x.key.name : !x.computed ? getProperty(x, true).value : null;
    let id = value.id;
    let noFuncIndex = false;
    if (typeof name === 'string' && !id) { id = { type: 'Identifier', name: x.kind === 'get' || x.kind === 'set' ? `${x.kind} ${name}` : name }; noFuncIndex = true; }
    // private names start with # which internal names reserve
    const jsName = x.key.type === 'PrivateIdentifier' && !value.id ? id.name : undefined;
    return { ...value, id, _noFuncIndex: noFuncIndex, strict: true, _noGlobalThis: true, _jsName: jsName, _closureSource: value._closureSource ?? value };
  };

  // private methods: static ones on the class, instance ones via the constructor
  const privateMethods = Object.create(null), privateValues = Object.create(null);
  for (const x of body) {
    if (x.type !== 'MethodDefinition' || x.key.type !== 'PrivateIdentifier') continue;

    const fn = elementValue(x, x.value);
    if (x.kind === 'method') privateMethods[x.key.name] = fn;
      else (privateMethods[x.key.name] ??= { type: 'ArrayExpression', elements: [ DEFAULT_VALUE, DEFAULT_VALUE ] }).elements[x.kind === 'get' ? 0 : 1] = fn;
  }
  for (const name in privateMethods) {
    const x = decl._privates[name];
    const value = privateValues[name] = reuseNamed(scope, generate(scope, privateMethods[name]));
    if (x.static) exprStmt(scope, builtinCall(scope, '__Porffor_private_add', [ generate(scope, identNode(x.map.name)), classRoot, value ]));
      else writeBinding(scope, x.fn, value);
  }

  const fieldInits = [];
  for (const x of privates) if (x.ctorFn) fieldInits.push(() => exprStmt(func, builtinCall(func, '__Porffor_private_add', [ generate(func, x.ctorMap), generate(func, thisNode()), generate(func, x.ctorFn) ])));
  const elementInits = fieldInits.length;

  // static then instance methods, then static then instance fields
  const decorations = [ [], [], [], [] ], defines = [];
  const define = fn => decorated ? defines.push(fn) : fn();
  let staticExtra = null, instanceExtra = null;
  // [ instance extra initializers, ...field records ]
  const instanceDecorations = [ { type: 'Literal', value: null } ];

  const staticInits = [];
  let classValue = classRoot;
  for (const x of body) {
    let { type, value, kind, static: _static, computed } = x;
    if (kind === 'constructor') continue;

    if (type === 'StaticBlock') {
      staticInits.push(() => genStmt(scope, { type: 'BlockStatement', body: x.body }));
      continue;
    }

    const isPrivate = x.key.type === 'PrivateIdentifier';
    const priv = isPrivate ? decl._privates[x.key.name] : null;
    const decorators = x.decorators.length > 0 ? evalDecorators(x.decorators) : null;
    const key = isPrivate ? null : getProperty(x, true);
    const k = isPrivate ? makeString(scope, '#' + x.key.name) : reuse(scope, toPropertyKey(scope, generate(scope, key), computed));
    const target = _static ? classRoot : classProto;

    const decoratorKind = type === 'PropertyDefinition' ? 'field' : type === 'AccessorProperty' ? 'accessor' : kind === 'method' ? 'method' : kind === 'get' ? 'getter' : 'setter';
    const decorate = (value, then) => decorators && decorations[(decoratorKind === 'field' ? 2 : 0) + (_static ? 0 : 1)].push(() => {
      let extra = valUndefined();
      if (type === 'MethodDefinition') extra = _static ? staticExtra ??= reuse(scope, generate(scope, { type: 'ArrayExpression', elements: [] }))
        : instanceExtra ??= reuseNamed(scope, generate(scope, { type: 'ArrayExpression', elements: [] }));
      then(reuseNamed(scope, builtinCall(scope, '__Porffor_decorate', [ decorators, makeString(scope, decoratorKind), value(), k,
        valBool(_static), isPrivate ? generate(scope, identNode(priv.map.name)) : valUndefined(), metadata, extra ])));
    });

    if (type !== 'MethodDefinition' && !_static && value) bindClassFieldInitializer(value, func.ast);
    value = elementValue(x, value ?? DEFAULT_VALUE);

    if (type === 'MethodDefinition' && isPrivate) {
      // get and set share one pair
      const holder = privateValues[x.key.name], slot = kind === 'get' ? 0 : 1;
      if (kind !== 'method') decorate(() => generate(scope, named(holder, slot)), fn => exprStmt(scope, generate(scope, {
        type: 'AssignmentExpression', operator: '=', left: named(holder, slot), right: named(fn) })));
        else decorate(() => holder, fn => _static ? exprStmt(scope, builtinCall(scope, '__Porffor_private_set', [ generate(scope, identNode(priv.map.name)), classRoot, fn ]))
          : writeBinding(scope, priv.fn, fn));
      continue;
    }

    if (type === 'MethodDefinition') {
      let fn = null;
      if (decorators) {
        const original = reuse(scope, nameByKey(scope, value, k, computed, kind));
        decorate(() => original, r => { fn = r; });
      }
      define(() => exprStmt(scope, builtinCall(scope, `__Porffor_object_class_${kind === 'method' ? 'method' : kind}`, [ target, k, fn ?? nameByKey(scope, value, k, computed, kind) ])));
      continue;
    }

    let pair = null;
    const storage = type === 'AccessorProperty' ? decl._privates[x._storage] : priv;
    if (type === 'AccessorProperty') {
      pair = reuseNamed(scope, builtinCall(scope, '__Porffor_accessor', [ generate(scope, identNode(storage.map.name)), k ]));
      if (isPrivate) {
        if (_static) exprStmt(scope, builtinCall(scope, '__Porffor_private_add', [ generate(scope, identNode(priv.map.name)), classRoot, pair ]));
          else writeBinding(scope, priv.fn, pair);
      } else define(() => {
        exprStmt(scope, builtinCall(scope, '__Porffor_object_class_get', [ target, k, generate(scope, named(pair, 0)) ]));
        exprStmt(scope, builtinCall(scope, '__Porffor_object_class_set', [ target, k, generate(scope, named(pair, 1)) ]));
      });
    }

    let record = null, slot = null;
    decorate(() => pair ?? valUndefined(), r => {
      record = r;
      if (!_static) slot = instanceDecorations.push(named(r)) - 1;
    });

    const init = (f, receiver, map, key, decorations) => {
      let v = nameByKey(f, value, key, computed, kind);
      if (decorations) v = builtinCall(f, '__Porffor_decorate_init', [ receiver, generate(f, decorations()), v ]);
      exprStmt(f, storage ? builtinCall(f, '__Porffor_private_add', [ map, receiver, v ]) : builtinCall(f, '__Porffor_object_class_value', [ receiver, key, v ]));
      if (decorations) exprStmt(f, builtinCall(f, '__Porffor_decorate_extra', [ receiver, generate(f, memberNode(decorations(), { type: 'Literal', value: 1 }, true)) ]));
    };
    if (_static) {
      staticInits.push(() => init(scope, classValue, storage && generate(scope, identNode(storage.map.name)), k, record && (() => named(record))));
      continue;
    }

    // computed keys are evaluated once
    let keyNode = () => !storage && generate(func, key);
    if (computed) {
      const keyGlobal = `#class_computed_prop${unitStableId(scope)}` + uniqId(scope);
      allocVar(scope, keyGlobal, true);
      assign(scope, Global(keyGlobal, T.jsval), k);
      keyNode = () => Global(keyGlobal, T.jsval);
    }
    fieldInits.push(() => init(func, generate(func, thisNode()), storage && generate(func, storage.ctorMap), keyNode(), decorators && (() => memberNode({ ...decl._decorationsCtor }, { type: 'Literal', value: slot }, true))));
  }

  for (const group of decorations) for (const x of group) x();
  for (const x of defines) x();
  if (instanceExtra) instanceDecorations[0] = named(instanceExtra);
  if (decl._decorations) {
    const list = reuse(scope, generate(scope, identNode(decl._decorations.name)));
    for (const x of instanceDecorations) exprStmt(scope, builtinCall(scope, '__Porffor_array_fastPush', [ list, x ? generate(scope, x) : valUndefined() ]));
  }
  // instance extra initializers run before the fields
  if (instanceExtra) fieldInits.splice(elementInits, 0, () => exprStmt(func, builtinCall(func, '__Porffor_decorate_extra', [ generate(func, thisNode()),
    generate(func, memberNode({ ...decl._decorationsCtor }, { type: 'Literal', value: 0 }, true)) ])));

  const classExtra = classDecorators ? reuse(scope, generate(scope, { type: 'ArrayExpression', elements: [] })) : null;
  if (classDecorators) {
    classValue = reuseNamed(scope, builtinCall(scope, '__Porffor_decorate', [ classDecorators, makeString(scope, 'class'), classRoot,
      name.startsWith('#') ? valUndefined() : makeString(scope, name.split('#')[0]), valBool(false), valUndefined(), metadata, classExtra ]));
    if (decl._boxed) genStmt(scope, { type: 'AssignmentExpression', operator: '=', left: memberNode(decl.id, identNode('v')), right: named(classValue) });
      else if (!expr) bindClass(classValue);
  }
  // C[Symbol.metadata] is only configurable
  if (decorated) exprStmt(scope, builtinCall(scope, '__Porffor_object_define', [ classValue, generate(scope, getObjProp('Symbol', 'metadata')), metadata, Const(T.i32, 0b0010) ]));
  if (staticExtra) exprStmt(scope, builtinCall(scope, '__Porffor_decorate_extra', [ classValue, staticExtra ]));

  scope.overrideThis = named(classValue);
  if (decl._staticThis?._refs) writeBinding(scope, decl._staticThis, classValue, TYPES.function);
  for (const x of staticInits) x();
  if (classExtra) exprStmt(scope, builtinCall(scope, '__Porffor_decorate_extra', [ classValue, classExtra ]));
  if (bindsClass && !decl._inLoop) bindClass(classValue);
  if (decl._tdzCheck) tdzInit(scope, name);

  scope.overrideThis = outerThis;

  // the constructor must be invoked via `new`; field initialisers run after super() in a
  // subclass (at the marker generateCall left), else at the top of the body
  const guard = collect(func, () => emitIf(func, Bin('==', T.i32, JvType(Local('#newtarget', T.jsval)), Const(T.i32, TYPES.undefined)),
    () => internalThrow(func, 'TypeError', `Class constructor ${unhackName(name)} requires 'new'`)));
  const inits = fieldInits.flatMap(x => collect(func, x));
  if (!spliceClassFieldInits(func.body, inits)) func.body.unshift(...inits);
  func.body.unshift(...guard);

  return expr ? classValue : valUndefined();
};

// super() can be nested (try, if), so its markers can be too
const spliceClassFieldInits = (list, inits) => {
  let found = false;
  for (let i = 0; i < list.length; i++) {
    if (list[i] === CLASS_FIELD_INIT_MARKER) {
      list.splice(i, 1, ...inits);
      i += inits.length - 1;
      found = true;
    } else if (Array.isArray(list[i]) && spliceClassFieldInits(list[i], inits)) found = true;
  }
  return found;
};

const generateTemplate = (scope, decl) => {
  const parts = [];
  const { expressions, quasis } = decl;
  for (let i = 0; i < quasis.length; i++) {
    const value = quasis[i].value.cooked;
    if (!byteStringable(value)) decl._type = TYPES.string;
    parts.push({ type: 'Literal', value });

    // substitutions use ToString, not the ToPrimitive of +
    if (i < expressions.length) {
      const t = knownType(scope, getNodeType(scope, expressions[i]));
      const primitive = t === TYPES.number || t === TYPES.boolean || t === TYPES.undefined || t === TYPES.string || t === TYPES.bytestring;
      parts.push(primitive ? expressions[i] : { type: 'CallExpression', callee: identNode('__ecma262_ToString'), arguments: [ expressions[i] ] });
    }
  }

  // primitives and strings join in one allocation
  if (parts.length > 2) {
    const values = parts.map((x, i) => {
      const v = generate(scope, x);
      return i < parts.length - 1 && nKind(v) !== K.Const && nKind(v) !== K.JvConst ? snapshot(scope, v) : v;
    });
    if (values.every(v => nType(v) === T.jsval || nType(v) === T.f64)) return StrJoin(values);
    return values.slice(1).reduce((a, b) => builtinCall(scope, '__Porffor_concatStrings', [ a, b ]), values[0]);
  }

  return generate(scope, parts[0]);
};

const generateTaggedTemplate = (scope, decl) => {
  const isRawCDefinitionBlock = str => /^\s*(?:static\s+)?(?:[A-Za-z_][A-Za-z0-9_]*\s+)+(?:\*\s*)?[A-Za-z_][A-Za-z0-9_]*\s*\([^;]*\)\s*\{/.test(str);
  const { quasis, expressions } = decl.quasi;
  if (decl.tag.name === '__Porffor_c') {
    if (Prefs.safe) throw new Error('Porffor.c is not allowed in --safe');
    const strings = quasis.map(x => x.value.raw);
    if (!expressions.length && (scope.topLevel || isRawCDefinitionBlock(strings[0]))) {
      rawHead.push(strings[0]);
      rawHeadUnits.push(unitOf(scope));
      return valUndefined();
    }

    const refs = expressions.map(expr => {
      const [ binding, global ] = lookupName(scope, expr.name);
      if (expr.type !== 'Identifier' || !binding) throw new Error('Porffor.c expects a local or global variable');
      return global ? Global(expr.name, binding.type) : Local(expr.name, binding.type);
    });
    stmt(scope, RawC(strings, ...refs));
    return valUndefined();
  }

  if (decl.tag.name === '__Porffor_link') {
    if (Prefs.safe) throw new Error('Porffor.link is not allowed in --safe');
    if (expressions.length) throw new Error('Porffor.link expects a literal');
    linkLibs.add(quasis[0].value.raw.trim());
    return valUndefined();
  }

  // one frozen strings array per site
  const unit = unitOf(scope);
  const name = decl.quasi._site ??= allocVar(scope, `#template_${unit}_${templateSites[unit] = (templateSites[unit] ?? 0) + 1}`, true);
  const site = Global(name, T.jsval);
  emitIf(scope, Bin('==', T.i32, JvType(site), Const(T.i32, TYPES.undefined)), () => {
    const array = values => reuse(scope, generate(scope, { type: 'ArrayExpression', elements: values.map(x => x == null ? DEFAULT_VALUE : { type: 'Literal', value: x }) }));
    const strings = array(quasis.map(x => x.value.cooked)), raw = array(quasis.map(x => x.value.raw));
    exprStmt(scope, builtinCall(scope, '__Object_freeze', [ raw ]));
    exprStmt(scope, builtinCall(scope, '__Porffor_object_define', [ strings, makeString(scope, 'raw'), raw, Const(T.i32, 0) ]));
    assign(scope, site, builtinCall(scope, '__Object_freeze', [ strings ]));
  });

  return generate(scope, {
    type: 'CallExpression',
    callee: decl.tag,
    arguments: [ { type: 'Identifier', name, _type: TYPES.array }, ...expressions ]
  });
};

// anonymous functions are named by source position so a unit's text is stable
let anonymousId = 0;
const anonymousName = decl => globalThis.precompile || decl.start == null ? `#${globalThis.precompile ? 'builtin_' : ''}anonymous${anonymousId++}` : `#anonymous_${decl.start}`;
const uniqId = scope => '_' + (scope.uniqId = (scope.uniqId ?? 0) + 1);
// a function's name for globals made for it, the same whatever other units hold: its unit and its place in the source,
// or its turn among its unit's functions without one. Its index counts every function before it in the program, so a
// function added in one unit would rename the globals of every unit after it, and they would all compile again
let unitFuncCounts = new Map();
const unitStableId = scope => {
  if (scope.start != null) return `${scope.start}_${scope.unit ?? ''}`;
  if (scope.unitLocalId == null) {
    const unit = scope.unit ?? '', n = unitFuncCounts.get(unit) ?? 0;
    unitFuncCounts.set(unit, n + 1);
    scope.unitLocalId = `n${n}_${unit}`;
  }
  return scope.unitLocalId;
};
let objectHackers = [], allObjectHackers = [], objectHackersSet = new Set();
// builtin members the program writes (eg RegExp.prototype.exec = f) stay real member accesses
let objectHackAssigned = new Set();
// builtin names the program binds itself (function String() {}) are its own, never the builtin's
let objectHackShadowed = new Set();

// without bigint literals or these names no BigInt can exist, so untyped values need no BigInt dispatch
let mayHaveBigInt = true;
// --bigint-by-unit: the same said of each unit (module) by itself, which is not JS: the units that name one. In a unit
// that names none a value of unknown type is taken for no BigInt, so - * / % ** and the bitwise operators, unary - and
// ~, ++ and -- give numbers there, as in a program that names none anywhere, and their slow paths ask ToNumber: a
// BigInt another unit hands such code throws the TypeError of +1n where JS would compute. What is known to be a BigInt
// (a literal, what BigInt() gave) computes as one in any unit, and + and the comparisons take one everywhere.
let bigIntUnits = null;
// --bigint-by-function: the same said of each top-level function that names none, in a unit that does name one
let bigIntFreeFuncs = null;
const numbersOnly = scope => !scope.name?.startsWith?.('#shared_') &&
  ((bigIntUnits != null && !bigIntUnits.has(scope.unit ?? '')) || (bigIntFreeFuncs != null && bigIntFreeFuncs.has(scope.name)));
const unknownMayBeBigInt = scope => mayHaveBigInt && !numbersOnly(scope);
const BIGINT_NAMES = new Set([ 'BigInt', 'BigInt64Array', 'BigUint64Array', 'getBigInt64', 'getBigUint64' ]);
const usesBigInt = node => {
  if (!node || typeof node !== 'object') return false;
  if (Array.isArray(node)) {
    for (let i = 0; i < node.length; i++) if (usesBigInt(node[i])) return true;
    return false;
  }
  if (node.type === 'Literal') return node.bigint != null || BIGINT_NAMES.has(node.value);
  if (node.type === 'Identifier') return BIGINT_NAMES.has(node.name);
  // new Function sources are only parsed while generating
  if ((node.type === 'CallExpression' || node.type === 'NewExpression') && node.callee.name === 'Function' &&
    node.arguments.some(x => /\d[\d_]*n\b/.test(x.value ?? x.quasis?.map(q => q.value.cooked).join('') ?? ''))) return true;
  if (node._evalParsed && usesBigInt(node._evalParsed)) return true;
  for (const k in node) if (k[0] !== '_' && k !== 'start' && k !== 'end' && usesBigInt(node[k])) return true;
  return false;
};

const find = (node, f, out = []) => {
  if (!node || typeof node !== 'object') return out;
  if (Array.isArray(node)) {
    for (let i = 0; i < node.length; i++) find(node[i], f, out);
    return out;
  }
  if (f(node)) out.push(node);
  for (const k in node) if (k[0] !== '_') find(node[k], f, out);
  return out;
};

const findAny = (node, f) => {
  if (!node || typeof node !== 'object') return false;
  if (Array.isArray(node)) {
    for (const x of node) if (findAny(x, f)) return true;
    return false;
  }
  if (f(node)) return true;
  for (const k in node) if (k[0] !== '_' && findAny(node[k], f)) return true;
  return false;
};

// specialize literal-arg calls to functions whose new Function sources use their params
const specializeFunctionSources = program => {
  const funcs = new Map();
  for (const x of program.body) {
    if (x.type !== 'FunctionDeclaration' || !x.params.every(p => p.type === 'Identifier')) continue;
    const names = x.params.map(p => p.name);
    if (!findAny(x.body, n => (n.type === 'CallExpression' || n.type === 'NewExpression') && n.callee.name === 'Function') ||
      findAny(x.body, n => n.name === 'arguments' || names.includes(n.type === 'AssignmentExpression' ? n.left.name : n.type === 'UpdateExpression' && n.argument.name))) continue;
    // only names that are nothing but this declaration and its direct calls
    if (find(program, n => n.name === x.id.name).length === find(program, n => n.type === 'CallExpression' && n.callee.name === x.id.name).length + 1) funcs.set(x.id.name, x);
  }
  if (funcs.size === 0) return;

  for (const call of find(program, n => n.type === 'CallExpression' && funcs.has(n.callee.name))) {
    const func = funcs.get(call.callee.name);
    if (call.arguments.length !== func.params.length || !call.arguments.every(x => x.type === 'Literal')) continue;
    call.callee = { ...structuredClone(func), type: 'FunctionExpression', id: null, params: [] };
    call.callee.body.body.unshift({ type: 'VariableDeclaration', kind: 'const', declarations: func.params.map((p, i) => ({ type: 'VariableDeclarator', id: identNode(p.name), init: call.arguments[i] })) });
    call.arguments = [];
  }
};

// node:ffi type codes, as runtime/node/ffi.js encodes signatures
const FFI_CODES = {
  __proto__: null,
  void: 0, int8: 1, i8: 1, uint8: 2, u8: 2, bool: 2, int16: 3, i16: 3, uint16: 4, u16: 4, int32: 5, i32: 5, uint32: 6, u32: 6,
  int64: 7, i64: 7, uint64: 8, u64: 8, float32: 9, f32: 9, float: 9, float64: 10, f64: 10, double: 10,
  pointer: 11, ptr: 11, string: 11, str: 11, buffer: 11, arraybuffer: 11, function: 11, char: 12
};

// a wrapper factory compiling a literal { arguments, return } signature to a typed call
const ffiWrapper = node => {
  if (node?.type !== 'ObjectExpression') return null;
  let ret = 'void', args = [];
  for (const x of node.properties) {
    const key = x.key?.name ?? x.key?.value;
    if (x.type !== 'Property' || x.computed) return null;
    if (key === 'return' && typeof x.value.value === 'string') ret = x.value.value;
      else if (key === 'arguments' && x.value.type === 'ArrayExpression' && x.value.elements.every(y => typeof y?.value === 'string')) args = x.value.elements.map(y => y.value);
      else return null;
  }
  if (!(ret in FFI_CODES) || args.length > 8 || !args.every(x => FFI_CODES[x])) return null;

  const codes = [ ret, ...args ].map(x => FFI_CODES[x]);
  let sig = codes.reduceRight((acc, x) => acc << 4n | BigInt(x), 0n);
  if (codes.some(x => x === 9 || x === 10)) sig |= 1n << 40n;

  const params = args.map((_, i) => 'a' + i).join(', ');
  const cArgs = Array.from({ length: 8 }, (_, i) => i < args.length ? '${a' + i + '}' : 'JV_UNDEFINED').join(', ');
  return parse(`(ptr, generic) => {
  let fn = ptr;
  return [ (${params}) => {
    const f = fn;
    let out, done = 0;
    Porffor.c\`\${done} = porf_ffi_direct((u64)\${f}.val, 0x${sig.toString(16)}ull, ${cArgs}, &\${out});\`;
    return done ? out : generic(${params});
  }, () => { fn = 0; } ];
}`).body[0].expression;
};

// literal signatures to dlopen, getFunctions and getFunction get a compiled wrapper as an extra argument
const specializeFfi = program => {
  if (Prefs.safe || !program.body.some(x => x.type === 'ClassDeclaration' && x.id?.name.startsWith('DynamicLibrary#m'))) return;
  for (const call of find(program, n => n.type === 'CallExpression')) {
    const callee = call.callee;
    const name = callee.type === 'Identifier' ? callee.name.split('#')[0] : callee.type === 'MemberExpression' && !callee.computed ? callee.property.name : null;
    const args = call.arguments;
    if (name === 'getFunction' && args.length === 2) {
      const wrapper = ffiWrapper(args[1]);
      if (wrapper) args.push(wrapper);
      continue;
    }

    const defs = name === 'dlopen' && args.length === 2 ? args[1] : name === 'getFunctions' && args.length === 1 ? args[0] : null;
    if (defs?.type !== 'ObjectExpression') continue;
    const properties = [];
    for (const x of defs.properties) {
      const wrapper = x.type === 'Property' && !x.computed && ffiWrapper(x.value);
      if (wrapper) properties.push({ type: 'Property', kind: 'init', key: x.key, value: wrapper, computed: false, method: false, shorthand: false });
    }
    if (properties.length > 0) args.push({ type: 'ObjectExpression', properties });
  }
};

// property names the program may define (keys, uncalled members, strings), so builtin method calls know what can shadow them
let definedKeys = new Set();
let preludeGlobals = new Map();
// linked modules' top-level variables, global storage even before their unit is generated
let moduleVars = new Set(), scriptVariables;
const collectDefinedKeys = program => {
  const out = new Set();
  // classes by name, and those with a Symbol.iterator: one that comes from a builtin class iterates it another way
  const classes = new Map(), iterated = [];
  const fromBuiltin = (node, seen = new Set()) => {
    if (!node.superClass || seen.has(node)) return false;
    seen.add(node);
    const supers = node.superClass.type === 'Identifier' ? classes.get(node.superClass.name) : null;
    return !supers || supers.some(x => fromBuiltin(x, seen));
  };
  const isIterator = key => key?.name === '__Symbol_iterator';
  const notGiven = new Set();
  const walk = (node, called = false) => {
    if (!node || typeof node !== 'object') return;
    if (Array.isArray(node)) {
      for (const x of node) walk(x);
      return;
    }
    switch (node.type) {
      case 'Literal':
        if (typeof node.value === 'string') out.add(node.value);
        break;
      case 'VariableDeclarator':
        if (node.id.type === 'ObjectPattern' && !globalThis.precompile && mayBeGlobal(node.init))
          for (const x of node.id.properties) if (x.key?.name) globalDemands.add(x.key.name);
        break;
      case 'CallExpression':
        if (!globalThis.precompile && mayBeGlobal(node.arguments[0]))
          for (const x of node.arguments) if (typeof x.value === 'string') globalDemands.add(x.value);
        // string keys passed after an object or listed in an array can name builtin members (verifyProperty(o, 'key'), for (const k of ['a', 'b']) o[k])
        if (!globalThis.precompile && (node.arguments.length > 1 ? typeof node.arguments[0].value !== 'string' :
          node.callee.property?.name === 'hasOwnProperty' || node.callee.property?.name === 'propertyIsEnumerable'))
          for (const x of node.arguments) if (typeof x.value === 'string') memberDemands.add(x.value);
        // falls through
      case 'NewExpression':
        // new Function sources are only parsed while generating
        if (node.callee.name === 'Function')
          for (const x of node.arguments) for (const w of (x.value ?? x.quasis?.map(q => q.value.cooked).join('') ?? '').match?.(/[\w$]+/g) ?? []) out.add(w);
        break;
      case 'ArrayExpression':
        if (!globalThis.precompile) for (const x of node.elements) if (typeof x?.value === 'string') memberDemands.add(x.value);
        break;
      case 'TemplateElement':
        out.add(node.value.cooked);
        break;
      case 'Property':
      case 'MethodDefinition':
      case 'PropertyDefinition':
        if (!node.computed) {
          const key = node.key.name ?? String(node.key.value);
          out.add(key);
          // names a getter is defined under in the source (getterDirect)
          if (node.kind === 'get') out.add('#get ' + key);
        }
        break;
      case 'MemberExpression':
        if (!node.computed && !called) out.add(node.property.name);
        break;
    }
    // writes to Array.prototype[Symbol.iterator] make arrays iterate through it
    const target = node.type === 'AssignmentExpression' ? node.left : node.operator === 'delete' ? node.argument : null;
    if (target?.object?.name === '__Array_prototype' && target.property.name === '__Symbol_iterator') out.add('#arrayIterator');
      else if (isIterator(target?.property) && target.object.property?.name !== 'prototype') out.add('#ownIterator');
    if (node.type === 'CallExpression' && node.callee.name === '__Object_defineProperty' && isIterator(node.arguments[1]) && node.arguments[0].property?.name !== 'prototype') out.add('#ownIterator');
    if (node.type === 'ClassDeclaration' || node.type === 'ClassExpression') {
      if (node.id) classes.set(node.id.name, [ ...classes.get(node.id.name) ?? [], node ]);
      if (node.superClass && node.body.body.some(x => !x.static && x.computed && isIterator(x.key))) iterated.push(node);
    }
    if (node.name === '__Symbol_hasInstance') out.add('#hasInstance');
    // builtin prototypes an object may be given, and prototypes replaced (instanceof): not one whose member is read,
    // that is compared, or that Object.keys and its like take
    if (node.type === 'MemberExpression') notGiven.add(node.object);
    if (node.type === 'BinaryExpression') notGiven.add(node.left).add(node.right);
    if (node.type === 'CallExpression' && /^__(Object|Reflect)_(?!create$|setPrototypeOf$|construct$)/.test(node.callee.name)) for (const x of node.arguments) notGiven.add(x);
    if (node.type === 'Identifier' && !notGiven.has(node)) {
      const proto = /^__([A-Za-z0-9]+)_prototype$/.exec(node.name);
      if (proto) out.add('#proto ' + proto[1]);
      if (node.name === '__Object_setPrototypeOf' || node.name === '__Reflect_setPrototypeOf') out.add('#setProto');
    }
    const given = node.type === 'AssignmentExpression' && [ 'prototype', '__proto__' ].includes(node.left.property?.name) ? node.right :
      node.type === 'Property' && (node.key.name ?? node.key.value) === '__proto__' ? node.value : null;
    if (given?.type === 'ArrayExpression') out.add('#proto Array');
    if (given?.type === 'NewExpression' && given.callee.name) out.add('#proto ' + given.callee.name);
    if (node.type === 'AssignmentExpression' && node.left.property?.name === '__proto__') out.add('#setProto');
    if (node.name === 'Proxy' || node.name === '__Proxy_revocable' || node.value === 'Proxy') out.add('Proxy');
    if (node._evalParsed) walk(node._evalParsed);
    for (const k in node) if (k[0] !== '_' && k !== 'start' && k !== 'end') walk(node[k], node.type === 'CallExpression' && k === 'callee');
  };
  walk(program);
  if (iterated.some(x => fromBuiltin(x))) out.add('#ownIterator');
  return out;
};

// builtin names the program binds and builtin members it writes (__X_y)
const builtinShadowsAndWrites = program => {
  const shadowed = new Set(), assigned = new Set();
  const bind = id => { if (id?.type === 'Identifier' && objectHackersSet.has(id.name)) shadowed.add(id.name); };
  const path = node => {
    if (node.type === 'Identifier') return node.name;
    if (node.type !== 'MemberExpression' || node.computed || node.property.type !== 'Identifier') return null;
    const obj = path(node.object);
    return obj == null ? null : obj + '_' + node.property.name;
  };
  const write = target => {
    if (target?.type !== 'MemberExpression') return;
    let p = path(target);
    if (p?.startsWith('globalThis_')) p = p.slice(11);
    if (p != null && p.includes('_')) assigned.add('__' + p);
    // strings of single bytes have their own copy of each method
    if (p?.startsWith('String_prototype_')) assigned.add('__Byte' + p);
  };
  // polyfill guards (Math.x = Math.x || ..., Math.x ||= ...) keep the builtin
  const sameMember = (a, b) => a?.type === 'MemberExpression' && b?.type === 'MemberExpression' && path(a) != null && path(a) === path(b);
  const keepsBuiltin = node => {
    const p = path(node.left);
    if (p == null || !hasFuncWithName('__' + p)) return false;
    if (node.operator === '||=' || node.operator === '??=') return true;
    return node.operator === '=' && node.right.type === 'LogicalExpression' && (node.right.operator === '||' || node.right.operator === '??') && sameMember(node.left, node.right.left);
  };
  const walk = node => {
    if (!node || typeof node !== 'object') return;
    if (Array.isArray(node)) {
      for (let i = 0; i < node.length; i++) walk(node[i]);
      return;
    }
    switch (node.type) {
      case 'FunctionDeclaration':
      case 'FunctionExpression':
      case 'ArrowFunctionExpression':
        if (node.type === 'FunctionDeclaration') bind(node.id);
        for (const x of node.params) bind(x);
        break;
      case 'ClassDeclaration':
      case 'VariableDeclarator':
        bind(node.id);
        break;
      case 'AssignmentExpression':
        if (!keepsBuiltin(node)) write(node.left);
        break;
      case 'UpdateExpression':
        write(node.argument);
        break;
      case 'UnaryExpression':
        if (node.operator === 'delete') write(node.argument);
        break;
    }
    for (const key in node) if (key !== 'start' && key !== 'end' && key[0] !== '_') walk(node[key]);
  };
  walk(program);
  return { shadowed, assigned };
};

// builtin namespace names (Math, JSON, ...) bound per scope, X.y stays a property access where X is bound
let hackScopeStack = null;
const hackShadowed = name => hackScopeStack ? hackScopeStack.some(x => x.has(name)) : objectHackShadowed.has(name);
const hackScopeNames = node => {
  let out = null;
  const add = id => { if (id?.type === 'Identifier' && objectHackersSet.has(id.name)) (out ??= new Set()).add(id.name); };
  const pattern = p => {
    if (!p) return;
    if (p.type === 'Identifier') return add(p);
    if (p.type === 'ObjectPattern') for (const x of p.properties) pattern(x.type === 'RestElement' ? x.argument : x.value);
    else if (p.type === 'ArrayPattern') for (const x of p.elements) pattern(x);
    else if (p.type === 'AssignmentPattern') pattern(p.left);
    else if (p.type === 'RestElement') pattern(p.argument);
  };
  // var and function declarations, not in nested functions or classes
  const hoisted = n => {
    if (!n || typeof n !== 'object') return;
    if (Array.isArray(n)) { for (let i = 0; i < n.length; i++) hoisted(n[i]); return; }
    if (n.type === 'FunctionDeclaration') return add(n.id);
    if (n.type === 'FunctionExpression' || n.type === 'ArrowFunctionExpression' || n.type === 'ClassDeclaration' || n.type === 'ClassExpression') return;
    if (n.type === 'VariableDeclaration' && n.kind === 'var') for (const d of n.declarations) pattern(d.id);
    for (const k in n) if (k[0] !== '_' && k !== 'start' && k !== 'end') hoisted(n[k]);
  };
  const lexical = body => {
    for (const x of body) {
      const d = x?.type === 'ExportNamedDeclaration' || x?.type === 'ExportDefaultDeclaration' ? x.declaration : x;
      if (d?.type === 'VariableDeclaration') for (const y of d.declarations) pattern(y.id);
        else if (d?.type === 'ClassDeclaration' || d?.type === 'FunctionDeclaration') add(d.id);
    }
  };
  switch (node.type) {
    case 'FunctionDeclaration': case 'FunctionExpression': case 'ArrowFunctionExpression':
      if (node.type === 'FunctionExpression') add(node.id);
      for (const x of node.params) pattern(x);
      hoisted(node.body);
      break;
    case 'Program': hoisted(node.body); lexical(node.body); break;
    case 'BlockStatement': case 'StaticBlock': lexical(node.body); break;
    case 'SwitchStatement': for (const c of node.cases) lexical(c.consequent); break;
    case 'ForStatement': if (node.init?.type === 'VariableDeclaration') lexical([ node.init ]); break;
    case 'ForInStatement': case 'ForOfStatement': if (node.left.type === 'VariableDeclaration') lexical([ node.left ]); break;
    case 'CatchClause': pattern(node.param); break;
    case 'ClassExpression': add(node.id); break;
  }
  return out;
};

const objectHack = node => {
  if (!node) return node;

  if (Array.isArray(node)) {
    for (let i = 0; i < node.length; i++) {
      const v = node[i], out = objectHack(v);
      if (out !== v) node[i] = out;
    }
    return node;
  }

  if (node.type === 'MemberExpression') {
    return (() => {
      if (node.computed || node.optional || node.property.type === 'PrivateIdentifier') return;

      let objectName = node.object.name;
      if (node.object.object?.name === 'globalThis' && !node.object.computed) objectName = node.object.property.name;

      // block length/name: accessible on functions / need method receivers. 'call' passes:
      // the checks below only rewrite when a __X_call builtin exists (only Function.prototype.call)
      if (node.object.name !== 'Porffor' && (node.property.name === 'length' || node.property.name === 'name')) {
        return;
      }
      if (node.property.name === '__proto__') return;
      if (node.property.name === 'propertyIsEnumerable' || node.property.name === 'hasOwnProperty' || node.property.name === 'isPrototypeOf') return;

      if (node.object.type !== 'Identifier' && node.object.type !== 'MemberExpression') return;
      if (objectName === 'undefined' || objectName === 'null' || objectName === 'NaN' || objectName === 'Infinity') return;
      if (node.object.type === 'Identifier' && hackShadowed(objectName)) return;

      let objectOut;
      if (!objectName) {
        objectOut = objectHack(node.object);
        objectName = objectOut?.name?.slice?.(2);
      }
      if (!objectName) return;
      if (!objectHackersSet.has(objectName)) {
        const u = objectName.indexOf('_');
        if (u <= 0 || !objectHackersSet.has(objectName.slice(0, u))) return;
      }

      const name = '__' + objectName + '_' + node.property.name;
      if (objectHackAssigned.has(name)) return;
      const inherited = '__TypedArray_' + node.property.name;
      if (TYPED_ARRAY_TYPES.some(t => TYPE_NAMES[t] === objectName) && hasFuncWithName(inherited)) return {
        type: 'Identifier',
        name: inherited,
        _builtinMember: true,
        _builtinThis: objectName
      };
      // accessors with a setter stay real member accesses, so assignments reach the setter
      if (!hasFuncWithName(name) && hasFuncWithName(name + '$set')) return;
      if ((!hasFuncWithName(name) && !(name in builtinVars) && !hasFuncWithName(name + '$get')) && (hasFuncWithName(objectName) || objectName in builtinVars || hasFuncWithName('__' + objectName) || ('__' + objectName) in builtinVars)) return;

      return {
        type: 'Identifier',
        name,
        _builtinMember: true
      };
    })() ?? {
      ...node,
      object: objectHack(node.object),
      property: node.computed ? objectHack(node.property) : node.property
    };
  }

  const names = hackScopeStack && hackScopeNames(node);
  if (names) hackScopeStack.push(names);
  for (const x in node) {
    if (x[0] === '_') continue;
    const value = node[x];
    if (value != null && typeof value === 'object') {
      if (Array.isArray(value)) {
        for (let i = 0; i < value.length; i++) {
          const v = value[i], out = objectHack(v);
          if (out !== v) value[i] = out;
        }
      } else if (value.type) {
        const out = objectHack(value);
        if (out !== value) node[x] = out;
      }
    }
  }
  if (names) hackScopeStack.pop();

  return node;
};

const funcByIndex = idx => idx == null ? null : funcsByIndex[idx];
const funcByName = name => funcByIndex(funcIndex[name]);
// a closure is only callable from within its defining function
const globalFuncByName = (scope, name) => {
  const func = funcByName(name);
  // a function expression's own name is only bound inside it, unless a declaration binds it (or a class's methods)
  if (func?.ast?.type === 'FunctionExpression' && !func.ast._porfDefaultName && !func.ast._varInit && !func.ast._onlyConstr) {
    for (let cursor = scope; cursor; cursor = cursor.parentFunc) if (cursor === func) return func;
    return null;
  }
  // one declared in a function is only bound inside it
  if (!func?.closureAware && (!func || func.internal || !func.parentFunc || func.parentFunc.topLevel || func.parentFunc.ast._evalBody)) return func;
  for (let cursor = scope; cursor; cursor = cursor.parentFunc) if (cursor === func.parentFunc) return func;
  return null;
};
const hasAmbiguousFuncName = name => funcNameCollisions?.[name] === true;
const setFuncIndex = (name, index) => {
  if (funcIndex[name] != null && funcIndex[name] !== index) {
    funcNameCollisions[name] = true;
  }

  funcIndex[name] = index;
};
const bindNamedFunction = (scope, name, func) => {
  if (!scope || !name || !func) return;

  scope.namedFuncBindings ??= Object.create(null);
  scope.namedFuncBindings[name] = func;
};
const hasScopedNamedFunction = (scope, name) => {
  for (let cursor = scope; cursor && !cursor.topLevel; cursor = cursor.parentFunc) {
    if (cursor.namedFuncBindings?.[name]) return true;
  }
  return false;
};
const resolveNamedFunction = (scope, name) => {
  for (let cursor = scope; cursor; cursor = cursor.parentFunc) {
    const func = cursor.namedFuncBindings?.[name];
    if (func) return func;
  }

  if (!hasAmbiguousFuncName(name)) return globalFuncByName(scope, name);
  return null;
};

// a user top-level function of the same name replaces the builtin prototype method (eg from the Intl polyfill)
const builtinShadow = name => name.includes('_prototype_') && funcIndex[name] != null ? userFuncByName.get(name) : null;

const builtinFuncByName = name => {
  const normal = funcByName(name);
  if (!normal || normal.internal) return normal;

  return internalFuncByName.get(name);
};

// by name: the first user and first internal function
const addFunc = func => {
  funcs.push(func);
  const byName = func.internal ? internalFuncByName : userFuncByName;
  if (!byName.has(func.name)) byName.set(func.name, func);
};
let irFinalizers;
let irFinalizerCount = 0;
const onFinalize = fn => { (irFinalizers ??= []).push(fn); irFinalizerCount++; };

// run once everything else converged, eg comptime hasFunc flags which cannot be revisited
let irLateFinalizers = [];
const onLateFinalize = fn => { irLateFinalizers.push(fn); };

// [ name, type, ... ]
const flatLocals = locals => {
  const out = [];
  for (const name in locals) out.push(name, locals[name].type);
  return out;
};

const MAX_GENERATE_DEPTH = 32;
let generateDepth = 0, deferredFuncs = [];
const generateDeferred = () => {
  for (const func of deferredFuncs) func.generate?.();
  deferredFuncs = [];
};

const generateFunc = (scope, decl, forceNoExpr = false) => {
  doNotMarkFuncRef = false;

  if (!decl.id) decl.id = { type: 'Identifier', name: anonymousName(decl) };
  const name = decl.id.name;
  const topLevel = !!decl._topLevel || decl.type === 'Program';
  const directCallOnly =
    // top-level functions are globals, but a module's are renamed
    (!scope.topLevel || (name.includes('#m') && !globalThis.precompile)) &&
    decl.type === 'FunctionDeclaration' &&
    directCallOnlyFunctionNode(decl);
  if (decl.type.startsWith('Class')) {
    const cls = { ...decl, id: { name } };
    const out = generateClass(scope, cls);
    return [ cls._classFunc, out ];
  }

  const params = decl.params ?? [];
  const arrow = decl.type === 'ArrowFunctionExpression' || decl.type === 'Program';

  const func = {
    start: decl.start,
    locals: Object.create(null),
    name,
    index: currentFuncIndex++,
    arrow,
    topLevel,
    isModule: !!decl._module && decl._unit != null,
    constr: !directCallOnly && !arrow && !decl.generator && !decl.async && !decl._method && !decl._builtinShadow,
    method: !arrow && (decl._method || decl._builtinShadow || decl.generator || decl.async),
    async: decl.async,
    generator: decl.generator,
    subclass: decl._subclass, _onlyConstr: decl._onlyConstr, _noGlobalThis: decl._noGlobalThis, jsName: decl._jsName,
    strict: decl.strict ?? scope.strict,
    usesArguments: decl._usesArguments,
    ast: decl,
    unit: decl._unit ?? decl._hoistedUnit ?? scope.unit,
    parentFunc: scope.name ? scope : null,
    namedFuncBindings: decl._bindings ?? null,
    selfAware: !!decl._selfAware,
    directCallOnly,
    inEval: decl._evalBody ? '#completion' : null,
    closureCaptures: decl._captures && Object.keys(decl._captures).length > 0 ? decl._captures : null,
    closureOwnLocals: decl._capturedVars && Object.keys(decl._capturedVars).length > 0 ? decl._capturedVars : null,
    closureCapturesThis: decl._capturesThis ?? null,
    closurePassThrough: !!decl._closurePassThrough,
    closureAware: decl.type !== 'Program' && closureAwareFunc({
      internal: false,
      name,
      topLevel,
      noClosureEnv: decl._noClosureEnv,
      closureCaptures: decl._captures && Object.keys(decl._captures).length > 0 ? decl._captures : null,
      closureCapturesThis: decl._capturesThis ?? null,
      closurePassThrough: !!decl._closurePassThrough
    }),
    closureOwnThis: !!decl._capturedThis,
    knownThisSlots: !arrow && !decl.generator && !decl.async && !decl._method && !decl._builtinShadow ? getKnownThisSlots(decl) : null,

    // render's C signature return type (IR T.*), porffor TYPES inference type rides in
    // `returnType`, coroutine kind in `flags` (async/generator bodies are otherwise plain)
    retType: topLevel ? T.none : T.jsval,
    returnType: topLevel ? TYPES.undefined : undefined,

    generate() {
      if (func.body) return;
      // past this depth functions wait for generateDeferred instead of recursing
      if (generateDepth === MAX_GENERATE_DEPTH) return void deferredFuncs.push(func);
      generateDepth++;
      try { func.generateBody(); } finally { generateDepth--; }
    },

    generateBody() {
      initBuilder(func);
      for (const p of func.params) func.locals[p.name] = { type: p.type, metadata: { param: true } };

      let body = decl.body;
      if (decl.type === 'ArrowFunctionExpression' && decl.expression) {
        // expression body desugars to a return
        body = { type: 'ReturnStatement', argument: decl.body };
        // (a block's statements may be a run of numbers)
        if (!globalThis.precompile && !decl._evalBody) body = { type: 'BlockStatement', body: [ body ] };
      }

      if (globalThis.precompile) {
        globalThis.funcBodies ??= {};
        globalThis.funcBodies[name] = body;
      }

      markVarHoists(func, body, !!decl._module || (decl.type === 'Program' && !globalThis.precompile));

      // pick numeric var storage before emitting refs
      if (!func.topLevel) {
        for (const [localName, variable] of Object.entries(decl._variables ?? {})) {
          if (func.hoists?.get(localName) !== HOIST_DECL) continue;
          if (variable.node?._storageType !== TYPES.number) continue;
          if (!(variable.node._storageInitSeen || variable.node._storageInitIn) || variable.node._storageHazardRef) continue;
          if (func.closureOwnLocals?.[localName] || func.closureCaptures?.[localName]) continue;
          allocVar(func, localName, false, storageInt(variable.node) ? (storageWide(variable.node) ? T.i64 : T.i32) : T.f64);
        }
      }

      // hoist function decls so earlier calls stay direct (module inits hoist their own)
      const moduleInits = decl.type === 'Program' && !decl._module && body.body.some(x => x._unit != null);
      // with module units only the program's own (unitless) declarations: the units hoist theirs in their inits
      if (body.type === 'BlockStatement') {
        let b = body.body, j = 0;
        if (b[0]?.directive) j++;
        for (let i = 0; i < b.length; i++) {
          if (b[i].type === 'FunctionDeclaration' && (!moduleInits || b[i]._unit == null)) b.splice(j++, 0, b.splice(i, 1)[0]);
        }
      }
      // module units' classes too, so earlier units can reach them
      if (body.type === 'BlockStatement') for (const x of body.body) if (x.type === 'ClassDeclaration' && x._refs && !x._classFunc) declareClass(func, x);

      if (hasClosureOwnEnv(func)) {
        const count = closureLayout(func).count;
        const parent = reuse(func, func.closureAware ? valOf(Local('#env', T.ptr), TYPES.__porffor_closureenv) : valUndefined());
        allocVar(func, '#closure_env_local');
        setLocalWithType(func, '#closure_env_local', false, makeClosureEnv(func, parent, count), false, TYPES.__porffor_closureenv);
      }

      // a named function expression sees its own name
      if (decl.type === 'FunctionExpression' && decl.id?.name && func.selfAware) {
        const selfName = decl._variable?.internalName ?? func.name;
        allocVar(func, selfName);
        setVarMetadata(func, selfName, false, { kind: 'function-name' });
        setLocalWithType(func, selfName, false, Local('#callee', T.jsval), false, TYPES.function);
        if (func.closureOwnLocals?.[selfName]?.node === decl) mirrorToClosureEnv(func, selfName);
      }

      // dynamic calls can deliver any receiver: prototype builtins coerce or type-guard #this by annotated type
      if (globalThis.precompile && func.overrideThisType != null && name.includes('_prototype_') && !name.startsWith('__Porffor_')) {
        const t = func.overrideThisType;
        const thisRef = () => Local('#this', T.jsval);
        const prettyName = name.slice(2).replace('_prototype_', '.prototype.');
        if (t === TYPES.string) {
          emitIf(func, Bin('!=', T.i32, JvType(thisRef()), Const(T.i32, TYPES.string)), () => {
            const nonNullish = () => internalThrow(func, 'TypeError', `${prettyName} expects 'this' to be non-nullish`);
            emitIf(func, Bin('==', T.i32, JvType(thisRef()), Const(T.i32, TYPES.undefined)), nonNullish);
            emitIf(func, Bin('==', T.i32, JvType(thisRef()), Const(T.i32, TYPES.object)),
              () => emitIf(func, Bin('==', T.i32, JvPtr(thisRef()), Const(T.u32, 0)), nonNullish));
            assign(func, thisRef(), builtinCall(func, '__ecma262_ToString', [ thisRef() ]));
            emitIf(func, Bin('==', T.i32, JvType(thisRef()), Const(T.i32, TYPES.bytestring)),
              () => assign(func, thisRef(), builtinCall(func, '__Porffor_bytestringToString', [ thisRef() ])));
          });
        } else if ([
          TYPES.number, TYPES.boolean, TYPES.promise, TYPES.symbol, TYPES.function,
          TYPES.set, TYPES.map, TYPES.weakref, TYPES.weakset, TYPES.weakmap,
          TYPES.arraybuffer, TYPES.sharedarraybuffer, TYPES.dataview
        ].includes(t)) {
          const guard = () => internalThrow(func, 'TypeError', `${prettyName} expects 'this' to be a ${TYPE_NAMES[t]}`);
          emitIf(func, Bin('!=', T.i32, JvType(thisRef()), Const(T.i32, t)),
            t === TYPES.number || t === TYPES.boolean
              ? () => {
                emitIf(func, Bin('!=', T.i32, JvType(thisRef()), Const(T.i32, primObjAlias[t])), guard);
                assign(func, thisRef(), Load('jsval', JvPtr(thisRef()), 0));
              }
              : t === TYPES.function
                ? () => emitIf(func, Bin('!=', T.i32, JvType(thisRef()), Const(T.i32, TYPES.proxy)), guard)
                : guard);
        }
      }

      if (hasClosureOwnEnv(func) && func.closureOwnThis && !func.subclass) mirrorToClosureEnv(func, '#this', { type: 'ThisExpression' });
      if (decl._thisBinding) writeBinding(func, decl._thisBinding, valUndefined());
      if (decl._newTargetBinding?._refs) writeBinding(func, decl._newTargetBinding, func.constr ? Local('#newtarget', T.jsval) : valUndefined());
      if (func.closureOwnLocals?.arguments) mirrorToClosureEnv(func, 'arguments');

      for (let i = 0; i < args.length; i++) {
        const { name: argName, def, destr, type, inferredType } = args[i];
        if (args[i].rest) allocVar(func, argName);
        // what every call passes is known and an annotation is only believed: the finding first (a number then
        // comes as an f64), unless the annotation asks for a raw type itself
        const typeAnno = type ? extractTypeAnnotation(type) : null;
        if (inferredType != null && typeAnno?.irType == null) {
          addVarMetadata(func, argName, false, { type: inferredType });
          typeUsed(func, inferredType);
        } else if (typeAnno) {
          addVarMetadata(func, argName, false, typeAnno);
          if (typeAnno.types) for (const x of typeAnno.types) typeUsed(func, x);
        }

        if (args[i].rest) {
          setLocalWithType(func, argName, false, Local('#rest', T.jsval), false, TYPES.array);
        } else if (def) {
          const ref = Local(argName, func.locals[argName]?.type ?? T.jsval);
          if (nType(ref) === T.jsval) emitIf(func, Bin('==', T.i32, JvType(ref), Const(T.i32, TYPES.undefined)), () => {
            const known = getNodeType(func, def);
            const value = generate(func, def, argName);
            assign(func, ref, nType(value) === T.jsval ? value : known != null && known !== TYPES.number ? valOf(value, known) : valNumber(value));
          });
        }

        if (destr) generateVarDstr(func, 'var', destr, { type: 'Identifier', name: argName }, undefined, false);

        // mirror as each param settles, a later default may be a closure reading it
        if (hasClosureOwnEnv(func) && func.closureOwnLocals?.[argName]) mirrorToClosureEnv(func, argName);
      }

      if (func.coroInit) exprStmt(func, Yield(valUndefined()));

      if (decl._baseClassFieldInit) stmt(func, CLASS_FIELD_INIT_MARKER);

      const plan = !moduleInits && !globalThis.precompile && typeFeedback ? feedbackPlan(func, decl, body) : null;
      if (moduleInits || (decl.type === 'Program' && !decl._module && !globalThis.precompile && body.body.length > INIT_SIZE)) generateModules(func, body.body);
      else if (plan) {
        // the fast copy first, ending in its own return; the generic one after it, entered only from a failed check.
        // What the fast copy learnt of its locals' types is put back to what it was, for the generic one to learn
        const saved = new Map(Object.entries(func.locals).map(([ k, v ]) => [ k, v.metadata ? { ...v.metadata } : v.metadata ]));
        func._feedbackPlan = plan;
        func._feedbackFast = true;
        genStmt(func, body);
        const last = func.body.at(-1);
        if (!isIrNode(last) || nKind(last) !== K.Return) generateReturn(func, {});
        func._feedbackFast = false;
        for (const [ k, meta ] of saved) if (func.locals[k]) func.locals[k].metadata = meta;
        genStmt(func, body);
      } else genStmt(func, body);

      if (func.topLevel && !decl._module) {
        func.export = true;

        // drain the microtask queue at program end when promises exist
        if (('Promise' in funcIndex) || ('__Porffor_promise_create' in funcIndex) || ('__Promise_resolve' in funcIndex) || ('__Promise_reject' in funcIndex) || funcs.some(f => f.async && !f.generator)) {
          exprStmt(func, builtinCall(func, '__Porffor_promise_runJobs', []));
        }
      }

      // implicit return on fall-off, via generateReturn so constructor coercion and void handling apply
      const lastStmt = func.body[func.body.length - 1];
      if (!isIrNode(lastStmt) || nKind(lastStmt) !== K.Return) generateReturn(func, {});

      if (!globalThis.precompile) {
        if (!func.topLevel && !func._hasFinalizer && !func.thisDefault && !decl._baseClassFieldInit && !func.subclass && !decl._onlyConstr) {
          func.locals = flatLocals(func.locals);
          func.tmpPool = func.tmpBusy = func.tmpCount = func.blockStack = func.hoists = null;
        }
        func.generate = func.generateBody = null;
      }
    }
  };
  decl._porfforFunc = func;
  // methods by name, for calls of them made direct when the callee is one of these (see devirtualCall)
  if (decl._method && !globalThis.precompile && !decl.generator && !decl.async && decl.id?.name) (methodFuncs[decl.id.name] ??= []).push(func);

  if (!decl._method && !decl._noFuncIndex) setFuncIndex(name, func.index);
  if (decl.type === 'FunctionDeclaration' && !decl._onlyConstr) bindNamedFunction(scope, name, func);
  if (func.topLevel && !decl._module) topLevelFunc = func;
  addFunc(func);
  funcsByIndex[func.index] = func;

  // found to return only numbers and only called directly (inferDirectCallParamTypes): an f64 comes back
  // (an annotated return type does not turn these findings off: it adds what they did not find, below)
  const returnAnno = typedInput && decl.returnType ? extractTypeAnnotation(decl.returnType, func.async && !func.generator) : null;
  if (decl._directReturnType === TYPES.number && returnAnno?.irType == null && !func.generator && !func.async && process.env.PORF_NO_RETURN_TYPES == null) {
    func.retType = T.f64;
    func.constr = false;
    typeUsed(func, TYPES.number);
    func.returnType = TYPES.number;
  }
  // found to return only arrays (inferDirectCallParamTypes): still a boxed value, of a type its callers know
  if (decl._directReturnType === TYPES.array && returnAnno?.irType == null && !func.generator && !func.async) {
    typeUsed(func, TYPES.array);
    func.returnType = TYPES.array;
  }
  if (returnAnno && func.returnType == null) {
    // (Promise<T> was unwrapped for an async function)
    const { type, types, irType } = returnAnno;
    if (irType != null) {
      func.retType = irType;
      // a raw return type cannot carry the constructed object
      if (irType !== T.jsval) func.constr = false;
    }
    if (type != null) { typeUsed(func, type); func.returnType = type; }
    else if (types != null) { func.returnTypes = types; for (const x of types) typeUsed(func, x); }
  }

  const args = [];
  // .length counts params before the first default or rest
  let jsLength;
  for (let i = 0; i < params.length; i++) {
    let argName, def, destr, typeAnnotation;
    const x = params[i];
    switch (x.type) {
      case 'Identifier': {
        argName = x.name;
        // x?: T may be undefined
        typeAnnotation = x.optional ? null : x.typeAnnotation;
        if (globalThis.precompile && argName === '_argc') { func.usesArguments = true; continue; }
        if (globalThis.precompile && i === 0 && argName === 'this' && !arrow) {
          // a TS this-param types the receiver, it is not a real argument
          func.method = true;
          func.constr = false;
          func._noGlobalThis = true;
          if (typeAnnotation) func.overrideThisType = extractTypeAnnotation(x).type;
          continue;
        }
        break;
      }
      case 'AssignmentPattern': {
        jsLength ??= args.length;
        def = x.right;
        typeAnnotation = x.typeAnnotation ?? x.left.typeAnnotation;
        if (x.left.name) argName = x.left.name;
        else { argName = '#arg_dstr' + i; destr = x.left; }
        break;
      }
      case 'RestElement': {
        jsLength ??= args.length;
        argName = x.argument.name ?? ('#arg_dstr' + i);
        if (!x.argument.name) destr = x.argument;
        func.hasRestArgument = true;
        args.push({ name: argName, destr, rest: true, type: typedInput && (x.typeAnnotation ?? x.argument.typeAnnotation) });
        continue;
      }
      default:
        argName = '#arg_dstr' + i; destr = x; break;
    }
    args.push({ name: argName, def, destr, type: typedInput && typeAnnotation,
      inferredType: !def && !destr ? decl._directParamTypes?.[args.length] : null });
  }

  // sloppy duplicate params: the last is the visible binding, earlier ones become hidden
  // slots so they still receive their positional argument without redeclaring the C param
  for (let i = 0; i < args.length; i++) {
    if (args[i].name[0] === '#') continue;
    for (let j = i + 1; j < args.length; j++) {
      if (args[j].name === args[i].name) {
        args[i].name = '#dupe_arg' + i + '_' + args[i].name;
        break;
      }
    }
  }

  func.coroInit = func.generator && args.some(a => a.def || a.destr);

  func.params = [];
  if (func.selfAware) func.params.push({ name: '#callee', type: T.jsval });
  if (func.closureAware) func.params.push({ name: '#env', type: T.ptr });
  if (func.constr) func.params.push({ name: '#newtarget', type: T.jsval }, { name: '#this', type: T.jsval });
  if (func.method) func.params.push({ name: '#this', type: T.jsval });
  for (const a of args) func.params.push(a.rest ? { name: '#rest', type: T.jsval } : {
    name: a.name,
    type: (a.type ? extractTypeAnnotation(a.type).irType : null) ?? (a.inferredType === TYPES.number ? T.f64 : T.jsval)
  });
  if (func.usesArguments) func.params.push({ name: '#allargs', type: T.jsval });
  if (decl._siteParam) func.params.push({ name: '#site', type: T.i32 });

  for (const p of func.params) func.locals[p.name] = { type: p.type, metadata: { param: true } };

  func.jsLength = jsLength ?? args.length;

  if (func.topLevel) func.generate();
  if (globalThis.precompile) func.generate();

  if (decl._doNotMarkFuncRef) doNotMarkFuncRef = true;
  const out = decl.type.endsWith('Expression') && !forceNoExpr ? materializeFunctionExpr(scope, func) : valUndefined();
  doNotMarkFuncRef = false;
  return [ func, out ];
};

const generateInit = (scope, body, unit, strict, bindings, params = []) => generateFunc(scope, {
  type: 'Program', id: { name: unit == null ? '#main_part' : `#mod_${unit}` }, _module: true, _script: unit == null && !Prefs.module, _unit: unit, strict, _bindings: bindings, params,
  _capturedVars: scope.ast._capturedVars, _capturedThis: scope.ast._capturedThis, _variables: scope.ast._variables,
  body: { type: 'BlockStatement', body }
})[0];

// each module's top level becomes init functions, short unitless code stays in #main
const generateModules = (scope, body) => {
  let unit = null, group = [];
  const flush = () => {
    if (unit == null && group.length <= INIT_SIZE) {
      for (const x of group) genStmt(scope, x);
      group = [];
      return;
    }

    let parts = [ group ];
    if (group.length > INIT_SIZE) {
      const funcs = group.filter(x => x.type === 'FunctionDeclaration'), rest = group.filter(x => x.type !== 'FunctionDeclaration');
      parts = [ funcs.concat(rest.splice(0, INIT_SIZE)) ];
      while (rest.length > 0) parts.push(rest.splice(0, INIT_SIZE));
    }

    const strict = scope.strict || group[0].directive === 'use strict';
    // later parts call functions the first declares
    const bindings = unit == null ? scope.namedFuncBindings ??= Object.create(null) : Object.create(null);
    for (const part of parts) stmt(scope, Call(generateInit(scope, part, unit, strict, bindings).index, [], T.none));
    group = [];
  };
  for (let i = 0; i < body.length; i++) {
    const x = body[i];
    if (!globalThis.precompile) body[i] = null;
    if (x._unit != unit) {
      flush();
      unit = x._unit;
    }
    group.push(x);
  }
  flush();
};

const identifierNames = (node, names) => {
  if (node == null || typeof node !== 'object') return names;
  if (Array.isArray(node)) {
    for (let i = 0; i < node.length; i++) identifierNames(node[i], names);
    return names;
  }
  if (node.type === 'Identifier') return names.add(node.name);
  for (const key in node) {
    if (key[0] !== '_' && key !== 'start' && key !== 'end') identifierNames(node[key], names);
  }
  return names;
};

const generateBlock = (scope, decl) => {
  inferBranchStart(scope);
  // strict block functions exist on entry: move one used earlier to just before that use (not the top, closures snapshot loop bindings)
  if (scope.strict && decl.body.some(x => x.type === 'FunctionDeclaration')) {
    const names = decl.body.map(x => identifierNames(x, new Set()));
    for (let j = 0; j < decl.body.length; j++) {
      const fn = decl.body[j];
      if (fn.type !== 'FunctionDeclaration') continue;
      const i = names.findIndex((x, k) => k < j && x.has(fn.id.name));
      if (i === -1) continue;
      decl.body.splice(i, 0, decl.body.splice(j, 1)[0]);
      names.splice(i, 0, names.splice(j, 1)[0]);
    }
  }
  genList(scope, decl.body);
  inferBranchEnd(scope);
  return scope.inEval ? completion(scope) : valUndefined();
};
const genList = (scope, list) => {
  let tried = 0, stretched = 0;
  for (let i = 0; i < list.length; i++) {
    wayMark(scope, list[i]);
    const run = thisAddRun(scope, list, i);
    if (run > 1) {
      genThisAdds(scope, list.slice(i, i + run));
      i += run - 1;
      continue;
    }
    const numbers = i < tried ? null : numberRun(scope, list, i);
    if (i >= stretched) {
      const n = stretchFrom(scope, list, i);
      stretched = i + Math.max(n, 1);
      // (all but a return is one run of numbers: that asks less)
      if (n > 0 && !(numbers?.places && numbers.n >= n - 1) && genStretch(scope, list.slice(i, i + n))) {
        i += n - 1;
        continue;
      }
    }
    if (numbers?.places) {
      genNumberRun(scope, list.slice(i, i + numbers.n), numbers);
      i += numbers.n - 1;
    } else {
      if (numbers) tried = i + numbers.n;
      if (!isEmptyNode(list[i])) genStmt(scope, list[i]);
    }
    if (scope.hoistedGenerates && list[i + 1]?.type !== 'FunctionDeclaration') {
      for (const func of scope.hoistedGenerates.splice(0)) func.generate?.();
    }
  }
};

// this.a = x; this.b = []; ...: a constructor's run of field adds whose values run no code and read nothing the adds
// change, so that all can be made first. As many as fill a group of eight slots, for one that begins a group
const thisAddRun = (scope, body, i) => {
  if (globalThis.precompile || process.env.PORF_NO_ADD_RUN || process.env.PORF_NO_ADD_INLINE) return 0;
  // a method's run stores keys its object has (Vector3's set): not adds
  if (!Prefs.ic || runsOnce(scope) || !scope.constr) return 0;
  const quiet = r => {
    if (r === null) return false;
    if (r.type === 'Identifier') {
      const v = r._resolvedVariable;
      return v ? !!v.node?._param && !r._tdz && !r._withs && !v.loopBody : r.name === 'undefined' && !r._withs;
    }
    if (r.type === 'Literal') return !r.regex;
    if (r.type === 'UnaryExpression') return r.operator === '-' && r.argument.type === 'Literal' && typeof r.argument.value === 'number';
    return r.type === 'ArrayExpression' && r.elements.every(quiet);
  };
  const keys = new Set();
  let n = 0;
  for (; i + n < body.length && n < 8; n++) {
    const e = body[i + n].type === 'ExpressionStatement' ? body[i + n].expression : null;
    if (e?.type !== 'AssignmentExpression' || e.operator !== '=') break;
    const l = e.left;
    if (l.type !== 'MemberExpression' || l.computed || l.optional || l.object.type !== 'ThisExpression' || l.property.type !== 'Identifier') break;
    if (keys.has(l.property.name) || l.property.name === '__proto__' || !quiet(e.right)) break;
    keys.add(l.property.name);
  }
  return n;
};

const genThisAdds = (scope, run) => {
  const o = reuse(scope, coerceValue(generate(scope, { type: 'ThisExpression' }), T.jsval));
  const vals = run.map(x => reuse(scope, coerceValue(generate(scope, x.expression.right), T.jsval)));
  const n = run.length, u32 = x => Const(T.u32, x), keys = run.map(x => x.expression.left.property.name);
  // see __Porffor_object_addsLearn
  const table = reuse(scope, DataRef(dataSeg(unitOf(scope), null, [ ...new Array(64).fill(0xff), ...new Array(8).fill(0) ])));
  const ptr = reuse(scope, Select(Bin('==', T.i32, JvType(o), Const(T.i32, TYPES.object)), JvPtr(o), u32(0)));
  const epoch = builtinGlobal('icEpoch', T.i32);
  const head = reuse(scope, Load('u32', ptr, 4));
  const e = reuse(scope, Bin('+', T.u32, table, Bin('&', T.u32, Bin('>>', T.u32, head, u32(12)), u32(48))));
  const known = Bin('&&', T.i32, Bin('&&', T.i32, Bin('==', T.u32, Load('u32', e, 0), head), Bin('==', T.i32, Load('i32', e, 4), epoch)),
    Bin('<=', T.u32, Load('u16', e, 10), Load('u16', ptr, 2)));
  const fused = collect(scope, () => {
    const values = reuse(scope, Load('u32', ptr, 12));
    const at = reuse(scope, Bin('+', T.u32, values, Load('u16', e, 12))), types = reuse(scope, Bin('+', T.u32, values, Load('u16', e, 14)));
    for (let k = 0; k < n; k++) stmt(scope, Store('f64', at, k * 8, JvNum(vals[k])));
    // the types in one store, or two
    for (let k = 0; k < n; k += 4) stmt(scope, Store(n === 2 ? 'u16' : 'u32', types, k, vals.slice(k, k + 4)
      .map((v, j) => Bin('<<', T.u32, Convert(T.u32, JvType(v), 0), u32(j * 8))).reduce((a, b) => Bin('|', T.u32, a, b))));
    stmt(scope, Store('u16', ptr, 0, Load('u16', e, 10)));
    stmt(scope, Store('u16', ptr, 6, Load('u16', e, 8)));
    const refs = vals.map(v => Bin('>', T.u32, Convert(T.u32, JvType(v), 0), u32(TYPES.boolean))).reduce((a, b) => Bin('||', T.i32, a, b));
    stmt(scope, If(refs, [ GcBarrier(JvPtr(o), Const(T.i32, TYPES.object), 1) ]));
  });
  const other = collect(scope, () => {
    // a few times an epoch only: a run storing keys the object has is never learnt
    stmt(scope, If(Bin('||', T.i32, Bin('!=', T.i32, Load('i32', table, 68), epoch), Bin('<', T.u32, Load('u32', table, 64), u32(8))),
      collect(scope, () => exprStmt(scope, builtinCall(scope, '__Porffor_object_addsLearn', [ o,
        generate(scope, { type: 'ArrayExpression', elements: keys.map(k => ({ type: 'Literal', value: k })) }), table ])))));
    const func = sharedFunc(`((o, ${keys.map((_, k) => 'v' + k)}) => { ${keys.map((k, i) => `o.${k} = v${i};`).join(' ')} })`, !!scope.strict);
    exprStmt(scope, Call(func.index, [ o, ...vals ], func.retType));
  });
  const made = If(Call('PORF_LIKELY', [ known ], T.i32), fused, other);
  markStores(made);
  stmt(scope, made);
};

// a const made by an array literal, or by a call found to return arrays (inferDirectCallParamTypes): an array wherever
// it can be read (before its declaration it throws). Only those two initializers, neither of which looks at another
// name: no cycles
const constArray = node => {
  const v = node._resolvedVariable, init = v?.kind === 'const' ? v.node?._declarator?.init : null;
  return init != null && process.env.PORF_NO_ARRAY_RETURN_TYPES == null &&
    (init.type === 'ArrayExpression' || (init.type === 'CallExpression' && !init.optional && init.callee.type === 'Identifier')) &&
    staticDirectArgType(init) === TYPES.array;
};

const staticDirectArgType = node => {
  if (!node) return null;
  if (typeof node._type === 'number') return node._type;
  if (node.type === 'CallExpression' && !node.optional && node.callee.type === 'Identifier') {
    // Math's functions (the parser made them __Math_x where Math is the global), and functions found to return numbers
    if (node.callee.name.startsWith('__Math_') && !node.callee._resolvedVariable) return numberMathName(node.callee.name.slice(7)) ? TYPES.number : null;
    const fn = node.callee._resolvedVariable?.node;
    const decl = fn?.type === 'FunctionDeclaration' ? fn : fn?._declarator?.init;
    return decl?._directReturnType ?? null;
  }
  if (node.type === 'Literal') {
    if (node.bigint != null) return TYPES.bigint;
    if (node.value === null) return TYPES.object;
    if (node.regex) return TYPES.regexp;
    if (typeof node.value === 'string') return byteStringable(node.value) ? TYPES.bytestring : TYPES.string;
    return TYPES[typeof node.value] ?? null;
  }
  if (node.type === 'Identifier') {
    if (node.name === 'undefined') return TYPES.undefined;
    if (node.name === 'NaN' || node.name === 'Infinity') return TYPES.number;
    if (node._resolvedVariable?.node?._directInferredType != null)
      return node._resolvedVariable.node._directInferredType;
    if (!node._noStorageInfer && node._resolvedVariable?.node?._storageType === TYPES.number) return TYPES.number;
    if (constArray(node)) return TYPES.array;
    return null;
  }
  if (node.type === 'UnaryExpression') {
    if (node.operator === '!') return TYPES.boolean;
    if (node.operator === 'void') return TYPES.undefined;
    if (node.operator === 'typeof') return TYPES.bytestring;
    if (node.operator === 'delete') return TYPES.boolean;
    const t = staticDirectArgType(node.argument);
    if (node.operator === '+') return TYPES.number;
    return t === TYPES.bigint || t === TYPES.number ? t : null;
  }
  if (node.type === 'BinaryExpression') {
    if (['==', '===', '!=', '!==', '>', '>=', '<', '<=', 'instanceof', 'in'].includes(node.operator)) return TYPES.boolean;
    const l = staticDirectArgType(node.left), r = staticDirectArgType(node.right);
    if (l === TYPES.bigint || r === TYPES.bigint)
      return l === TYPES.bigint && r === TYPES.bigint ? TYPES.bigint : null;
    // mixing with a BigInt throws
    if (node.operator !== '+') return !mayHaveBigInt || l === TYPES.number || r === TYPES.number ? TYPES.number : null;
    return l === TYPES.number && r === TYPES.number ? TYPES.number : null;
  }
  if (node.type === 'UpdateExpression') {
    const t = staticDirectArgType(node.argument);
    return t === TYPES.bigint || t === TYPES.number ? t : null;
  }
  if (node.type === 'AssignmentExpression') {
    if (node.operator === '=') return staticDirectArgType(node.right);
    if (['||=', '&&=', '??='].includes(node.operator)) return null;
    const l = staticDirectArgType(node.left), r = staticDirectArgType(node.right);
    if (node.operator !== '+=') {
      if (l === TYPES.bigint || r === TYPES.bigint)
        return l === TYPES.bigint && r === TYPES.bigint ? TYPES.bigint : null;
      return !mayHaveBigInt || l === TYPES.number || r === TYPES.number ? TYPES.number : null;
    }
    return l === TYPES.number && r === TYPES.number ? TYPES.number : null;
  }
  if (node.type === 'SequenceExpression') return staticDirectArgType(node.expressions.at(-1));
  if (node.type === 'ConditionalExpression' || node.type === 'LogicalExpression') {
    const l = staticDirectArgType(node.consequent ?? node.left);
    const r = staticDirectArgType(node.alternate ?? node.right);
    return l != null && l === r ? l : null;
  }
  if (node.type === 'ArrayExpression') return TYPES.array;
  if (node.type === 'ObjectExpression') return TYPES.object;
  return null;
};

const directArgType = (call, i) => call.arguments.slice(0, i + 1).some(x => x.type === 'SpreadElement') ? null :
  i < call.arguments.length ? staticDirectArgType(call.arguments[i]) : TYPES.undefined;

const inferDirectCallParamTypes = root => {
  const infos = new Map();
  for (const decl of root._directCallDecls ?? []) {
    if (directCallOnlyFunctionNode(decl)) infos.set(decl, decl._directCalls);
  }

  // propagate argument types through direct-only call chains
  let changed;
  do {
    changed = false;
    for (const [decl, calls] of infos) {
      for (let i = 0; i < (decl.params?.length ?? 0); i++) {
        const param = decl.params[i];
        if (param?.type !== 'Identifier' || param._directInferredType != null || param._funcOverwrite) continue;

        let inferred = null;
        let valid = calls.length > 0;
        for (const call of calls) {
          const type = directArgType(call, i);
          if (type == null || (inferred != null && inferred !== type)) { valid = false; break; }
          inferred = type;
        }
        if (valid && inferred != null) {
          param._directInferredType = inferred;
          // assigned in the function: every assignment has to give the type too (tried with the type assumed, for
          // x *= 2 and x++; a later round tries again once the values it is assigned are typed)
          if (param._paramWrites?.some(x => x == null || staticDirectArgType(x) !== inferred)) param._directInferredType = null;
            else changed = true;
        }
      }
      // every return a number and the end never reached: its callers get an f64, not a boxed value
      // every return an array (a literal, or a call of a function found to return one: a vector library's create()):
      // the value stays boxed, and what a call gives is known to be an array, so a const made by one (a module's
      // scratch vectors) is read and written as an array, with no dispatch on its type at each access
      if (decl._directReturnType == null && !decl.generator && !decl.async) {
        const body = decl.body;
        const returns = type => body?.type !== 'BlockStatement' ? staticDirectArgType(body) === type
          : body.body.at(-1)?.type === 'ReturnStatement' && (decl._returnNodes ?? []).every(r => r.argument && staticDirectArgType(r.argument) === type);
        if (returns(TYPES.number)) {
          decl._directReturnType = TYPES.number;
          changed = true;
        } else if (process.env.PORF_NO_ARRAY_RETURN_TYPES == null && returns(TYPES.array)) {
          decl._directReturnType = TYPES.array;
          changed = true;
        }
      }
    }
  } while (changed);

  for (const [decl] of infos) {
    // only number has a specialized user-function ABI
    const inferred = (decl.params ?? []).map(param =>
      param._directInferredType === TYPES.number ? TYPES.number
        // an array at every call: passed boxed as before, and known to be one in the function
        : param._directInferredType === TYPES.array && process.env.PORF_NO_ARRAY_RETURN_TYPES == null ? TYPES.array : undefined);
    if (inferred.some(type => type != null)) decl._directParamTypes = inferred;
  }
};

let userFuncByName, internalFuncByName, rawHeadUnits, globals, funcs, funcsByIndex, funcIndex, funcNameCollisions, currentFuncIndex, depth, data, dataUnits, dataKeys, dataCache, modular, rawHead, linkLibs, builtinGlobalInits, includedBuiltinGlobalInits, usedTypes, globalInfer, builtinFuncs, builtinVars, builtinPrototypeFuncs, builtinStaticFuncs, builtinPrototypeGetters, builtinPrototypeObjectGetters, topLevelFunc;

export default (program, opts = {}) => {
  resetIrCaches();
  const entryName = opts.entryName ?? '#main';
  globals = Object.create(null);
  funcs = []; funcsByIndex = []; userFuncByName = new Map(); internalFuncByName = new Map();
  methodFuncs = Object.create(null);
  typeSiteKeys = [];
  if (process.env.PORF_TYPE_FEEDBACK && !globalThis.precompile) typeFeedback = JSON.parse(process.getBuiltinModule('fs').readFileSync(process.env.PORF_TYPE_FEEDBACK, 'utf8'));
  // the training build's site names, for scripts/type-feedback.mjs
  if (process.env.PORF_TYPE_PROFILE && process.env.PORF_TYPE_PROFILE !== '1' && !globalThis.precompile) {
    const out = process.env.PORF_TYPE_PROFILE + '.sites.json';
    process.on('exit', () => process.getBuiltinModule('fs').writeFileSync(out, JSON.stringify(typeSiteKeys)));
  }
  builtinMethodNames = null;
  funcIndex = Object.create(null);
  funcNameCollisions = Object.create(null);
  depth = [];
  data = [];
  dataUnits = [];
  dataKeys = [];
  dataCache = new Map();
  modular = !!program._units;
  rawHead = [];
  rawHeadUnits = [];
  linkLibs = new Set();
  builtinGlobalInits = [];
  includedBuiltinGlobalInits = new Set();
  irFinalizers = [];
  irFinalizerCount = 0;
  irLateFinalizers = [];
  memberDemands = new Set();
  globalDemands = new Set();
  iteratorDemands = new Set();
  fullPrototypes.clear();
  topLevelFunc = null;
  onFinalize(() => resolveMemberDemands(topLevelFunc));
  currentFuncIndex = 0;
  unitFuncCounts = new Map();
  icSites = Object.create(null);
  onceSites = new Map();
  newSites = Object.create(null);
  templateSites = Object.create(null);
  sharedFuncs = new Map();
  newProtoSites = 0;
  usedTypes = new Set([ TYPES.undefined, TYPES.number, TYPES.boolean, TYPES.function ]);
  globalInfer = Object.create(null);

  if (!builtinFuncs) {
    builtinFuncs = BuiltinFuncs();
    builtinVars = BuiltinVars({ builtinFuncs });

    builtinPrototypeFuncs = new Map();
    builtinStaticFuncs = new Map();
    builtinPrototypeGetters = new Map();
    builtinPrototypeObjectGetters = new Map();
    for (const x in builtinFuncs) {
      const ind = x.indexOf('_prototype_');
      if (x.startsWith('__') && ind !== -1) {
        let name = x.slice(ind + '_prototype_'.length);
        if (name.endsWith('$set')) continue;
        const getters = name.endsWith('$get');
        if (getters) name = name.slice(0, -'$get'.length);
        const map = getters ? builtinPrototypeGetters : builtinPrototypeFuncs;
        const entries = map.get(name);
        if (entries) entries.push(x);
        else map.set(name, [ x ]);
      } else if (x.startsWith('#get___') && x.endsWith('_prototype')) {
        builtinPrototypeObjectGetters.set(x.slice(7, -'_prototype'.length), x);
      } else if (/^__[A-Z][A-Za-z0-9]*_[A-Za-z$][A-Za-z0-9$]*$/.test(x) && !x.startsWith('__Porffor_') && !builtinFuncs[x].comptime) {
        const name = x.slice(x.indexOf('_', 2) + 1);
        const entries = builtinStaticFuncs.get(name);
        if (entries) entries.push(x);
        else builtinStaticFuncs.set(name, [ x ]);
      }
    }

    const getObjectName = x => x.startsWith('__') && x.slice(2, x.indexOf('_', 2));
    allObjectHackers = [ ...new Set(Object.keys(builtinFuncs).map(getObjectName).concat(Object.keys(builtinVars).map(getObjectName)).filter(x => x && (globalThis.precompile || x !== 'TypedArray'))) ];
    semantic.objectHack = objectHack;
  }

  // a user top-level decl shadowing a builtin name disables the object hack for it:
  // its member accesses are real property accesses
  {
    const userDecls = new Set();
    for (const x of program.body) {
      if (x.type === 'FunctionDeclaration' || x.type === 'ClassDeclaration') {
        if (x.id?.name) userDecls.add(x.id.name);
      } else if (x.type === 'VariableDeclaration') {
        for (const d of x.declarations) if (d.id?.type === 'Identifier') userDecls.add(d.id.name);
      }
    }
    objectHackers = userDecls.size > 0 ? allObjectHackers.filter(x => !userDecls.has(x)) : allObjectHackers;
    objectHackersSet = new Set(objectHackers);
    semantic.objectHackers = objectHackers;
    semantic.objectHackersSet = objectHackersSet;
  }
  if (program._usesTemporal) {
    const polyfill = parse(temporalPolyfillSource).body;
    for (const x of polyfill) { x._polyfill = true; if (program._units) x._unit = 'temporal'; }
    program.body = polyfill.concat(program.body);
  }
  if (program._usesIntl) {
    let polyfill = parse(intlPolyfillSource).body;
    if (program._usesIntl !== true) {
      // unregistered services and hooks are never referenced, so never compiled
      const { services, hooks } = program._usesIntl;
      polyfill = polyfill.filter(x => x.expression?.callee?.name !== 'I$defineService' || services.has(x.expression.arguments[2].value));
      const hookObject = polyfill.find(x => x.expression?.left?.name === '$IntlHooks$').expression.right;
      hookObject.properties = hookObject.properties.filter(x => hooks.has(x.key.name));
    }
    for (const x of polyfill) { x._polyfill = true; if (program._units) x._unit = 'intl'; }
    // its replacements of builtin prototype methods are methods: not constructors, no prototype
    for (const x of polyfill) if (x.type === 'FunctionDeclaration' && x.id.name.includes('_prototype_')) x._builtinShadow = true;
    program.body = polyfill.concat(program.body);
  }
  if (program._usesTemporal || program._usesIntl) {
    const tz = parse(tzSource).body;
    for (const x of tz) { x._polyfill = true; if (program._units) x._unit = 'tz'; }
    program.body = tz.concat(program.body);
  }

  // module declarations are not global object properties, polyfill ones are not enumerable
  preludeGlobals = new Map();
  moduleVars = new Set();
  for (const x of program.body) {
    if (x._unit == null && !x._polyfill) continue;
    const names = x.type === 'VariableDeclaration' ? x.declarations.flatMap(d => patternNames(d.id, [])) : x.id ? [ x.id.name ] : [];
    for (const name of names) preludeGlobals.set(name, !!x._polyfill);
    if (x._unit != null && x.type === 'VariableDeclaration') for (const name of names) moduleVars.add(name);
  }

  // todo/perf: make this lazy per func (again)
  // semantic relies on object hack happening before
  if (sawUsing()) program = desugarUsing(program);
  letAssignedClasses(program);
  specializeFunctionSources(program);
  specializeFfi(program);
  const builtinUses = builtinShadowsAndWrites(program);
  objectHackAssigned = builtinUses.assigned;
  objectHackShadowed = globalThis.precompile ? new Set() : builtinUses.shadowed;
  hackScopeStack = globalThis.precompile ? null : [];
  program = objectHack(program);
  hackScopeStack = null;
  // what a variable holds is worked out there, and arithmetic may give a BigInt
  semantic.bigints = !globalThis.precompile && usesBigInt(program);
  if (semantic.bigints && (Prefs.bigintByFunction || Prefs.bigintByUnit)) {
    const unit = x => x._unit ?? x._hoistedUnit ?? '', units = new Set(program.body.filter(usesBigInt).map(unit));
    for (const x of program.body) x._numbersOnly = Prefs.bigintByUnit && !units.has(unit(x)) || Prefs.bigintByFunction && x.type === 'FunctionDeclaration' && !usesBigInt(x);
  }
  namesFloat32 = !globalThis.precompile && find(program, x => x.type === 'Identifier' && x.name === 'Float32Array').length > 0;
  namesFloat64 = !globalThis.precompile && find(program, x => x.type === 'Identifier' && x.name === 'Float64Array').length > 0;
  if (Prefs.closures) program = semantic(program);
  if (sawUsing()) program.body = desugarTopLevelUsing(program.body);
  takenFrom(globalThis.precompile || process.env.PORF_NO_NUMBER_RUNS ? null : program, methodFuncs, builtinMethodName);
  // module classes are declared before their unit runs, their hidden bindings with them
  for (const x of program.body) if (x._unit != null && x._home && x.type === 'ClassDeclaration') {
    moduleVars.add(x._home.name);
    for (const { map, fn } of Object.values(x._privates)) {
      moduleVars.add(map.name);
      if (fn) moduleVars.add(fn.name);
    }
  }
  mayHaveBigInt = globalThis.precompile || semantic.bigints || usesBigInt(program);
  bigIntUnits = null;
  bigIntFreeFuncs = null;
  if (Prefs.bigintByFunction && mayHaveBigInt && !globalThis.precompile) {
    bigIntFreeFuncs = new Set();
    for (const x of program.body) if (x.type === 'FunctionDeclaration' && x.id && !usesBigInt(x)) bigIntFreeFuncs.add(x.id.name);
  }
  if (Prefs.bigintByUnit && mayHaveBigInt && !globalThis.precompile) {
    bigIntUnits = new Set();
    const units = new Set();
    for (const x of program.body) {
      const unit = x._unit ?? x._hoistedUnit ?? '';
      units.add(unit);
      if (usesBigInt(x)) bigIntUnits.add(unit);
    }
    // PORF_BIGINT_UNITS=1 at compile time: which units keep BigInt arithmetic
    if (process.env.PORF_BIGINT_UNITS) {
      const names = new Map((program._units ?? []).map(x => [ x.id, x.name ]));
      console.error(`porffor: ${bigIntUnits.size} of ${units.size} units name BigInt: ${[ ...bigIntUnits ].map(x => names.get(x) ?? (x || '(the program itself)')).join(', ')}`);
    }
  }
  if (mayHaveBigInt) usedTypes.add(TYPES.bigint);
  definedKeys = collectDefinedKeys(program);
  globalObjectUsed = usesGlobalObject(program, !Prefs.module);
  dynamicScope = false, suspendAt = [];
  scanDynamicScope(program);
  if (Prefs.p) {
    // skip statements the linker appends
    const last = getLastNode(program.body.filter(x => !x._linkerAppended));
    const lastIndex = program.body.indexOf(last);
    if (lastIndex !== -1 && last.type === 'ExpressionStatement') {
      program.body.splice(lastIndex, 1,
        {
          type: 'VariableDeclaration', kind: 'const',
          declarations: [ { type: 'VariableDeclarator', id: identNode('#repl_result'), init: last.expression } ]
        },
        {
          type: 'ExpressionStatement',
          expression: { type: 'CallExpression', callee: identNode('__Porffor_promise_runJobs'), arguments: [] }
        },
        {
          ...last,
          // the repl pipes output back to its terminal, so colors are always on
          expression: { type: 'CallExpression', callee: identNode(Prefs.repl ? '__Porffor_print' : '__console_log'), arguments: [ identNode('#repl_result'), ...(Prefs.repl ? [ { type: 'Literal', value: true } ] : []) ] }
        }
      );
    }
  }
  inferDirectCallParamTypes(program);
  scriptVariables = program._variables;

  generateFunc({}, {
    type: 'Program',
    id: { name: entryName },
    _topLevel: true,
    // linked modules' statements can come before the script's own directives
    strict: Prefs.module || program.body.some(x => x._unit == null && x.directive === 'use strict'),
    _captures: program._captures,
    _capturedVars: program._capturedVars,
    _capturesThis: program._capturesThis,
    _capturedThis: program._capturedThis,
    _variables: program._variables,
    _variableIds: program._variableIds,
    _usesArguments: program._usesArguments,
    body: {
      type: 'BlockStatement',
      body: program.body
    }
  });
  if (!globalThis.precompile) {
    program.body = null;
    program._variableIds = null;
  }

  if (!globalThis.precompile && funcs.some(f => f.async && !f.generator)) {
    includeBuiltin(topLevelFunc, '__Porffor_promise_resolve');
    includeBuiltin(topLevelFunc, '__ecma262_RejectPromise');
  }

  for (const f of funcs.slice()) if (f.referenced || f.export) f.generate?.();
  generateDeferred();

  for (let pass = 0; pass < 64; pass++) {
    const beforeFinalizers = irFinalizerCount;
    const beforeFuncs = funcs.length;
    const beforeTypes = usedTypes.size;

    let w = 0;
    for (let i = 0; i < irFinalizers.length; i++) {
      const fn = irFinalizers[i];
      if (!fn()) irFinalizers[w++] = fn;
    }
    irFinalizers.length = w;
    for (const f of funcs.slice()) if (f.referenced || f.export) f.generate?.();
    generateDeferred();

    if (irFinalizerCount === beforeFinalizers && funcs.length === beforeFuncs && usedTypes.size === beforeTypes &&
      // a body generated in this pass may have been the first to reference a function before it in the list
      !funcs.some(f => (f.referenced || f.export) && f.generate && !f.body)) {
      if (irLateFinalizers.length === 0) break;
      const late = irLateFinalizers;
      irLateFinalizers = [];
      for (const f of late) f();
    }
    if (pass === 63) throw new Error('IR finalizers did not converge');
  }
  irFinalizers.length = 0;
  // every arm of every type switch is there now
  const shared = new Set(sharedFuncs.values()), byIndex = new Map(funcs.map(f => [ f.index, f ]));
  if (!globalThis.precompile) for (const f of funcs) if (f.body && !f.internal) shareReads(f, f.body, x => !byIndex.get(x)?.internal && !shared.has(byIndex.get(x)));

  // (a chunk keeps its 256 sites' room whatever it uses: its inline entries are found past them, and zeros are not stored)

  if (builtinGlobalInits.length !== 0) topLevelFunc.body.unshift(...builtinGlobalInits);

  // render input: funcs indexed by func.index, ungenerated ones null (tree-shaken to a trapping stub), globals as {name, type}
  const renderFuncs = [];
  if (globalThis.precompile) {
    for (const f of funcs) renderFuncs[f.index] = f.body ? f : null;
  } else {
    // only what render reads, the rest pins the ast
    for (const f of funcs) {
      if (!f.body) { renderFuncs[f.index] = null; continue; }
      renderFuncs[f.index] = {
        name: f.name,
        index: f.index,
        unit: f.unit,
        params: f.params,
        locals: Array.isArray(f.locals) ? f.locals : flatLocals(f.locals),
        body: f.body,
        retType: f.retType,
        returnType: f.returnType,
        async: f.async,
        generator: f.generator,
        hasAwait: f.hasAwait,
        constr: f.constr,
        _onlyConstr: f._onlyConstr,
        strict: f.strict,
        internal: f.internal,
        indirect: f.indirect,
        isModule: f.isModule,
        jsLength: f.jsLength,
        jsName: f.jsName,
        start: f.start,
        coroInit: f.coroInit,
        hasTry: f.hasTry,
        usual: f.usual
      };
    }
  }

  const renderGlobals = [];
  for (const name in globals) {
    renderGlobals.push({ name, type: globals[name].type ?? T.jsval });
  }

  const out = {
    funcs: renderFuncs,
    data,
    dataUnits,
    dataKeys,
    units: program._units ?? null,
    linkLibs: [ ...linkLibs ],
    globals: renderGlobals,
    entry: entryName,
    prefs: rawHead.length ? { ...Prefs, rawHead: [ Prefs.rawHead, ...rawHead ].filter(Boolean).join('\n'), rawHeadBlocks: [ ...(Prefs.rawHead ? [ Prefs.rawHead ] : []), ...rawHead ], rawHeadUnits: [ ...(Prefs.rawHead ? [ null ] : []), ...rawHeadUnits ] } : Prefs,
    usedTypes,
    bigints: mayHaveBigInt
  };

  // let the ast and codegen tables be collected before render
  resetIrCaches();
  globals = funcs = funcsByIndex = userFuncByName = internalFuncByName = funcIndex = funcNameCollisions = depth = null;
  data = dataUnits = dataKeys = dataCache = null;
  rawHead = linkLibs = builtinGlobalInits = includedBuiltinGlobalInits = usedTypes = globalInfer = topLevelFunc = null;
  sharedFuncs = suspendAt = memberDemands = globalDemands = iteratorDemands = icSites = templateSites = scriptVariables = null;
  methodFuncs = newSites = onceSites = unitFuncCounts = null;
  takenFrom(null, null, null);
  irFinalizers = irLateFinalizers = null;
  objectHackAssigned = objectHackShadowed = definedKeys = preludeGlobals = moduleVars = null;
  pendingLabels.length = 0;

  return out;
};
