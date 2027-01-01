// A jsval is one 64-bit word (render.js), while the C written by the emitter, the library and the runtime asks for its
// x.val and x.type, as if it had both. Here each of these becomes what that is of the word. Going over a text twice is harmless.
// Nothing may be stored to .val or .type: make a new value. A member of that name in someone else's struct is asked
// for with ->.

// where what `.val` or `.type` at `at` is asked of begins
const word = k => k >= 48 && k <= 57 || k >= 65 && k <= 90 || k === 95 || k >= 97 && k <= 122;
const operand = (c, at) => {
  let i = at;
  while (i > 0) {
    const e = c.charCodeAt(i - 1);
    if (e === 41 || e === 93) { // ) ]
      let depth = 0;
      do {
        const k = c.charCodeAt(--i);
        if (k === 41 || k === 93) depth++; else if (k === 40 || k === 91) depth--;
      } while (depth > 0 && i > 0);
      // a call or an element: what stands before it belongs to it, a cast doesn't
      const k = c.charCodeAt(i - 1);
      if (i > 0 && (word(k) || k === 93 || k === 41 && !/\((?:const )?\w+ ?\**\)$/.test(c.slice(Math.max(i - 24, 0), i)))) continue;
      break;
    }
    while (i > 0 && word(c.charCodeAt(i - 1))) i--;
    if (c[i - 1] === '.') i--;
      else if (c[i - 2] === '-' && c[i - 1] === '>') i -= 2;
      else break;
  }
  return i;
};
const SEEN = /"(?:[^"\\\n]|\\.)*"|'(?:[^'\\\n]|\\.)+'|\/\/[^\n]*|\.(val|type)\b(?! *=[^=])(?: (==|!=) (\d+u?\b(?!\.)))?|\(jsval\) ?\{/g;
export const inWords = c => {
  const edits = []; // [ at, how many go, what comes, order ]
  SEEN.lastIndex = 0;
  for (let m; m = SEEN.exec(c); ) {
    const at = m.index;
    if (m[1]) {
      const from = operand(c, at);
      if (m[1] === 'type') {
        if (m[2]) edits.push([ from, 0, `${m[2] === '!=' ? '!' : ''}JIS(` ], [ at, m[0].length, `, ${parseInt(m[3])}u)` ]);
          else edits.push([ from, 0, 'JT(' ], [ at, 5, ')' ]);
      } else {
        const cast = c.slice(from - 5, from);
        if (cast === '(u32)' && c.slice(from - 11, from - 5) === 'MEM + ') edits.push([ from - 5, 5, 'JA(' ], [ at, 4, ')' ]);
          else if (cast === '(u32)') edits.push([ from - 5, 5, 'JP(' ], [ at, 4, ')' ]);
          else edits.push([ from, 0, 'JV(' ], [ at, 4, ')' ]);
      }
    } else if (m[0][0] === '(') {
      let i = at + m[0].length, depth = 1;
      for (; depth > 0; i++) { const k = c[i]; if (k === '{' || k === '(') depth++; else if (k === '}' || k === ')') depth--; }
      edits.push([ at, m[0].length, 'JMK(' ], [ i - 1, 1, ')' ]);
    }
  }
  if (!edits.length) return c;
  edits.forEach((e, n) => e.push(n));
  // of two that begin at one place the one of the longer operand is outside
  edits.sort((a, b) => a[0] - b[0] || (a[1] === 0 && b[1] === 0 ? b[3] - a[3] : a[1] - b[1]));
  const out = [];
  let done = 0;
  for (const [ at, n, s ] of edits) { out.push(c.slice(done, at), s); done = at + n; }
  out.push(c.slice(done));
  return out.join('')
    // where an object is, 0 for anything else
    .replace(/\bJIS\((\w+), (\d+)u\) \? JP\(\1\)/g, 'JIS($1, $2u) ? JA($1)')
    .replace(/\bJT\((\w+)\) == JT\(PORF_ASK\)/g, '$1.b == ~0ull')
    .replace(/\bporf_gc_type_can_reference\((?:\(i32\))?JT\((\w+)\)\)/g, 'JREF($1)');
};
