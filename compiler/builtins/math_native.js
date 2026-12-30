export default () => {
  const number = (name, c, params = [ 'x' ]) => `export const __Math_${name} = (${params.map(p => `${p}: any`).join(', ')}): number => {
${params.map(p => `  let ${p}_: f64 = __ecma262_ToNumber(${p});`).join('\n')}
  let out: f64 = 0;
  Porffor.c\`${c.replaceAll('OUT', '${out}').replace(/\b[A-Z]\b/g, x => `\${${x.toLowerCase()}_}`)}\`;
  return out;
};
`;
  return [
    ...[ 'exp', 'log2', 'log', 'log10', 'expm1', 'log1p', 'sqrt', 'cbrt', 'sin', 'cos', 'tan', 'sinh', 'cosh', 'tanh', 'asinh', 'acosh', 'atanh', 'asin', 'acos', 'atan', 'floor', 'ceil', 'trunc' ].map(x => number(x, `OUT = ${x}(X);`)),
    number('abs', 'OUT = fabs(X);'),
    number('round', 'OUT = porf_round(X);'),
    number('atan2', 'OUT = atan2(Y, X);', [ 'y', 'x' ]),
    // C gives 1 where the language has NaN
    number('pow', 'OUT = Y != Y || (X == 1.0 || X == -1.0) && isinf(Y) ? NAN : pow(X, Y);', [ 'x', 'y' ]),
    number('sign', 'OUT = X != X || X == 0.0 ? X : copysign(1.0, X);'),
    number('clz32', 'OUT = (f64)porf_clz32(porf_to_uint32(X));'),
    number('fround', 'OUT = (f64)(f32)X;'),
    // ties to even
    number('f16round', `const f64 a = fabs(X);
if (a != a || a == 0.0 || a == INFINITY) OUT = X;
else if (a >= 65520.0) OUT = copysign(INFINITY, X);
else {
  int e;
  frexp(a, &e);
  if (e < -13) e = -13;
  const f64 ulp = ldexp(1.0, e - 11);
  OUT = copysign(nearbyint(a / ulp) * ulp, X);
}`),
    number('imul', 'OUT = (f64)(i32)(porf_to_uint32(X) * porf_to_uint32(Y));', [ 'x', 'y' ])
  ].join('') + `
let randomA: u64 = 0;
let randomB: u64 = 0;
// xoroshiro128+, seeded by the system on first use
export const __Porffor_prng = (): u64 => {
  let a: u64 = randomA;
  let b: u64 = randomB;
  let out: u64 = 0;
  Porffor.c\`if ((\${a} | \${b}) == 0) { if (getentropy(&\${a}, 8) || getentropy(&\${b}, 8)) abort(); \${b} |= 1; }
\${out} = \${a} + \${b};
\${b} ^= \${a};
\${a} = (\${a} << 24 | \${a} >> 40) ^ \${b} ^ \${b} << 16;
\${b} = \${b} << 37 | \${b} >> 27;\`;
  randomA = a;
  randomB = b;
  return out;
};
// PORF_RANDOM_SEED=<n>: mulberry32 from n instead, the same numbers a page gets from that generator written in JS, so
// a benchmark's two runs, or a browser's and a build's, play the same game. Its 32 bits land where random's 53 come from
export const __Porffor_random = (): u64 => {
  let seeded: i32 = 0;
  let out: u64 = 0;
  Porffor.c\`static int asked = -1;
static u32 st;
if (asked < 0) { const char* s = getenv("PORF_RANDOM_SEED"); asked = s && *s; if (asked) st = (u32)strtoul(s, NULL, 10); }
if (asked) { u32 t = (st += 0x6D2B79F5u); t = (t ^ (t >> 15)) * (t | 1u); t ^= t + (t ^ (t >> 7)) * (t | 61u); \${out} = (u64)(t ^ (t >> 14)) << 32; \${seeded} = 1; }\`;
  if (seeded == 0) out = __Porffor_prng();
  return out;
};
export const __Math_random = (): number => {
  const bits: u64 = __Porffor_random();
  let out: f64 = 0;
  Porffor.c\`\${out} = (f64)(\${bits} >> 11) * 0x1p-53;\`;
  return out;
};
`;
};
