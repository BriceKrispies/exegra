// Text, numbers, regular expressions and dates of the body language: the JavaScript copies of
// formal/Exegra/Fn/Text.lean, Regex.lean and Time.lean, held to them by the case table
// (tests/fixtures/fn-cases.json). Regular expressions run on the same Pike VM as the core rather than
// on RegExp, so both give the same leftmost-first match in linear time.

/** @typedef {{ranges: [number, number][], neg: boolean}} CSet */
/**
 * @typedef {{k: 'set', s: CSet} | {k: 'empty'} | {k: 'cat', a: Re, b: Re} | {k: 'alt', a: Re, b: Re}
 *   | {k: 'star' | 'plus' | 'opt', a: Re, g: boolean} | {k: 'group', n: number, a: Re} | {k: 'bol'} | {k: 'eol'}} Re
 */
/** @typedef {{k: 'set', s: CSet} | {k: 'split', x: number, y: number} | {k: 'jmp', x: number} | {k: 'save', n: number} | {k: 'bol'} | {k: 'eol'} | {k: 'done'}} Inst */
/** @typedef {{code: Inst[], groups: number}} Prog */

/** A pattern the subset does not take. */
export class PatternError extends Error {}

/** ASCII-exact case: only A-Z and a-z change. @param {string} s */
export const asciiLower = (s) => s.replace(/[A-Z]/g, (c) => String.fromCharCode(c.charCodeAt(0) + 32));
/** @param {string} s */
export const asciiUpper = (s) => s.replace(/[a-z]/g, (c) => String.fromCharCode(c.charCodeAt(0) - 32));

/** Lean's String.splitOn, an empty separator splitting into characters. @param {string} s @param {string} sep */
export const splitOn = (s, sep) => (sep === '' ? [...s] : s.split(sep));

/** Characters i to j (exclusive) by scalar value, clamped. @param {string} s @param {number} i @param {number} j */
export const sliceChars = (s, i, j) => [...s].slice(i, Math.max(i, j)).join('');

/** @param {string} s @param {string} p @param {string} r */
export const replaceAll = (s, p, r) => (p === '' ? s : s.split(p).join(r));

/** A count argument as the core reads it: a negative or fractional count is truncated toward 0. @param {number} n */
export const countOf = (n) => (n < 0 ? 0 : Math.floor(n));

/** An optional sign and at least one decimal digit. @param {string} s @returns {bigint|undefined} */
export function parseZ(s) {
  const m = /^([+-]?)([0-9]+)$/.exec(s);
  if (!m) return undefined;
  const n = BigInt(m[2]);
  return m[1] === '-' ? -n : n;
}

/** A decimal number: an optional sign, digits, and optionally a point and digits. @param {string} s @returns {[bigint, bigint]|undefined} */
export function parseDecimal(s) {
  const m = /^([+-]?)([0-9]+)(?:\.([0-9]+))?$/.exec(s);
  if (!m) return undefined;
  const frac = m[3] ?? '';
  let num = BigInt(m[2] + frac);
  if (m[1] === '-') num = -num;
  return [num, 10n ** BigInt(frac.length)];
}

/** The exact rational of a number, by its shortest decimal text. @param {number} x @returns {[bigint, bigint]} */
export function ratParts(x) {
  const m = /^(-?)(\d+)(?:\.(\d+))?(?:e([+-]\d+))?$/.exec(String(x));
  if (!m) throw new Error(`cannot read ${x}`);
  const frac = m[3] ?? '';
  const exp = Number(m[4] ?? 0) - frac.length;
  const num = BigInt(m[2] + frac) * (exp > 0 ? 10n ** BigInt(exp) : 1n);
  const den = exp < 0 ? 10n ** BigInt(-exp) : 1n;
  return [m[1] ? -num : num, den];
}

/** Integer division rounding half to even. @param {bigint} n @param {bigint} d d > 0 */
function roundHalfEven(n, d) {
  let q = n / d;
  let r = n % d;
  if (r < 0n) { q -= 1n; r += d; }
  const twice = 2n * r;
  if (twice > d || (twice === d && q % 2n !== 0n)) q += 1n;
  return q;
}

/** A rational with `places` digits after the point, rounded half to even. @param {bigint} num @param {bigint} den @param {number} places */
export function formatFixed(num, den, places) {
  const m = roundHalfEven(num * 10n ** BigInt(places), den);
  const neg = m < 0n;
  let digits = (neg ? -m : m).toString().padStart(places + 1, '0');
  const text = places === 0 ? digits : `${digits.slice(0, digits.length - places)}.${digits.slice(digits.length - places)}`;
  return neg ? `-${text}` : text;
}

// Regular expressions.

const DIGIT = [[48, 57]];
const WORD = [[48, 57], [65, 90], [95, 95], [97, 122]];
const SPACE = [[9, 10], [12, 13], [32, 32]];
const ESCAPABLE = '\\.+*?()|[]{}^$-/';
const MAX_REP = 100;
const MAX_CODE = 20000;

/** @param {string} c @returns {CSet} */
function escSet(c) {
  /** @type {Record<string, CSet>} */
  const known = {
    d: { ranges: /** @type {any} */ (DIGIT), neg: false }, D: { ranges: /** @type {any} */ (DIGIT), neg: true },
    w: { ranges: /** @type {any} */ (WORD), neg: false }, W: { ranges: /** @type {any} */ (WORD), neg: true },
    s: { ranges: /** @type {any} */ (SPACE), neg: false }, S: { ranges: /** @type {any} */ (SPACE), neg: true },
    n: { ranges: [[10, 10]], neg: false }, t: { ranges: [[9, 9]], neg: false }, r: { ranges: [[13, 13]], neg: false },
  };
  if (known[c]) return known[c];
  if (ESCAPABLE.includes(c)) { const n = /** @type {number} */ (c.codePointAt(0)); return { ranges: [[n, n]], neg: false }; }
  throw new PatternError(`unknown escape \\${c}`);
}

const cp = (/** @type {string} */ c) => /** @type {number} */ (c.codePointAt(0));

/** @param {string} pattern @returns {Re} */
function parse(pattern) {
  const cs = [...pattern];
  let i = 0;
  let groups = 0;
  const peek = (k = 0) => cs[i + k];
  /** @returns {[number, number|undefined]} */
  const count = () => {
    const num = () => {
      const start = i;
      while (i < cs.length && cs[i] >= '0' && cs[i] <= '9') i++;
      if (i === start) return undefined;
      return cs.slice(start, i).reduce((a, d) => 10 * a + Number(d), 0);
    };
    const lo = num();
    if (lo === undefined) throw new PatternError('a count is expected after {');
    if (peek() === '}') { i++; return [lo, lo]; }
    if (peek() === ',' && peek(1) === '}') { i += 2; return [lo, undefined]; }
    if (peek() === ',') {
      i++;
      const hi = num();
      if (hi === undefined) throw new PatternError('a count is expected after ,');
      if (peek() !== '}') throw new PatternError('missing }');
      i++;
      if (hi < lo) throw new PatternError(`the count ${lo},${hi} is reversed`);
      return [lo, hi];
    }
    throw new PatternError('missing }');
  };
  /** @param {Re} a @param {number} k @returns {Re} */
  const times = (a, k) => (k === 0 ? { k: 'empty' } : { k: 'cat', a, b: times(a, k - 1) });
  /** @param {Re} a @param {boolean} g @param {number} k @returns {Re} */
  const upTo = (a, g, k) => (k === 0 ? { k: 'empty' } : { k: 'opt', a: { k: 'cat', a, b: upTo(a, g, k - 1) }, g });
  /** @param {Re} a @returns {Re} */
  const quantify = (a) => {
    for (;;) {
      const c = peek();
      if (c !== '*' && c !== '+' && c !== '?' && c !== '{') return a;
      i++;
      let lo = 0, hi;
      if (c === '{') {
        [lo, hi] = count();
        if (lo > MAX_REP || (hi ?? lo) > MAX_REP) throw new PatternError(`a count above ${MAX_REP}`);
      }
      const g = peek() === '?' ? (i++, false) : true;
      if (c === '*') a = { k: 'star', a, g };
      else if (c === '+') a = { k: 'plus', a, g };
      else if (c === '?') a = { k: 'opt', a, g };
      else a = { k: 'cat', a: times(a, lo), b: hi === undefined ? { k: 'star', a, g } : upTo(a, g, hi - lo) };
    }
  };
  /** @returns {[number, number][]} */
  const klass = () => {
    /** @type {[number, number][]} */
    const acc = [];
    for (;;) {
      if (i >= cs.length) throw new PatternError('missing ]');
      const a = cs[i];
      if (a === ']') { i++; return acc; }
      if (a === '\\' && i + 1 < cs.length) {
        const s = escSet(cs[i + 1]);
        if (s.neg) throw new PatternError(`\\${cs[i + 1]} inside a class`);
        acc.push(...s.ranges);
        i += 2;
        continue;
      }
      if (cs[i + 1] === '-' && i + 2 < cs.length) {
        const b = cs[i + 2];
        if (b === ']') { acc.push([cp(a), cp(a)], [45, 45]); i += 2; continue; }
        if (cp(b) < cp(a)) throw new PatternError(`the range ${a}-${b} is reversed`);
        acc.push([cp(a), cp(b)]);
        i += 3;
        continue;
      }
      acc.push([cp(a), cp(a)]);
      i++;
    }
  };
  /** @returns {Re} */
  const atom = () => {
    const c = peek();
    if (c === undefined) throw new PatternError('an empty atom');
    if (c === '(') {
      if (peek(1) === '?') {
        if (peek(2) !== ':') throw new PatternError('only (?: ...) groups are supported');
        i += 3;
        const a = alt();
        if (peek() !== ')') throw new PatternError('missing )');
        i++;
        return a;
      }
      i++;
      const n = ++groups;
      const a = alt();
      if (peek() !== ')') throw new PatternError('missing )');
      i++;
      return { k: 'group', n, a };
    }
    if (c === '[') {
      i++;
      const neg = peek() === '^';
      if (neg) i++;
      return { k: 'set', s: { ranges: klass(), neg } };
    }
    i++;
    if (c === '.') return { k: 'set', s: { ranges: [[10, 10]], neg: true } };
    if (c === '^') return { k: 'bol' };
    if (c === '$') return { k: 'eol' };
    if (c === '\\') {
      if (i >= cs.length) throw new PatternError('a trailing \\');
      return { k: 'set', s: escSet(cs[i++]) };
    }
    if ('*+?{'.includes(c)) throw new PatternError(`nothing to repeat before ${c}`);
    if (c === ']' || c === '}') throw new PatternError(`an unmatched ${c}`);
    return { k: 'set', s: { ranges: [[cp(c), cp(c)]], neg: false } };
  };
  /** @returns {Re} */
  const cat = () => {
    /** @type {Re} */
    let acc = { k: 'empty' };
    while (i < cs.length && peek() !== '|' && peek() !== ')') {
      const a = quantify(atom());
      acc = acc.k === 'empty' ? a : { k: 'cat', a: acc, b: a };
    }
    return acc;
  };
  /** @returns {Re} */
  const alt = () => {
    const a = cat();
    if (peek() === '|') { i++; return { k: 'alt', a, b: alt() }; }
    return a;
  };
  const re = alt();
  if (i < cs.length) throw new PatternError('an unmatched )');
  return /** @type {any} */ ({ k: 'group', n: 0, a: re, groups });
}

/** @param {Re} re @param {number} pc @returns {Inst[]} */
function comp(re, pc) {
  switch (re.k) {
    case 'set': return [{ k: 'set', s: re.s }];
    case 'empty': return [];
    case 'bol': case 'eol': return [{ k: re.k }];
    case 'cat': { const ca = comp(re.a, pc); return [...ca, ...comp(re.b, pc + ca.length)]; }
    case 'alt': {
      const ca = comp(re.a, pc + 1);
      const cb = comp(re.b, pc + 2 + ca.length);
      return [{ k: 'split', x: pc + 1, y: pc + 2 + ca.length }, ...ca, { k: 'jmp', x: pc + 2 + ca.length + cb.length }, ...cb];
    }
    case 'star': {
      const ca = comp(re.a, pc + 1);
      const out = pc + 2 + ca.length;
      return [re.g ? { k: 'split', x: pc + 1, y: out } : { k: 'split', x: out, y: pc + 1 }, ...ca, { k: 'jmp', x: pc }];
    }
    case 'plus': {
      const ca = comp(re.a, pc);
      const out = pc + ca.length + 1;
      return [...ca, re.g ? { k: 'split', x: pc, y: out } : { k: 'split', x: out, y: pc }];
    }
    case 'opt': {
      const ca = comp(re.a, pc + 1);
      const out = pc + 1 + ca.length;
      return [re.g ? { k: 'split', x: pc + 1, y: out } : { k: 'split', x: out, y: pc + 1 }, ...ca];
    }
    case 'group': return [{ k: 'save', n: 2 * re.n }, ...comp(re.a, pc + 1), { k: 'save', n: 2 * re.n + 1 }];
  }
}

/** Compile a pattern of the subset. @param {string} pattern @returns {Prog} */
export function compileRegex(pattern) {
  const re = /** @type {any} */ (parse(pattern));
  const code = [...comp(re, 0), { k: /** @type {const} */ ('done') }];
  if (code.length > MAX_CODE) throw new PatternError('the pattern is too large');
  return { code, groups: re.groups + 1 };
}

/** @param {CSet} s @param {number} c */
const test = (s, c) => s.ranges.some(([lo, hi]) => lo <= c && c <= hi) !== s.neg;

/**
 * The leftmost-first match at or after `start`: its captures as code point offsets.
 * @param {Prog} p @param {number[]} cs @param {number} start @returns {(number|null)[]|undefined}
 */
function search(p, cs, start) {
  const n = cs.length;
  /** @typedef {{list: [number, (number|null)[]][], seen: boolean[]}} St */
  const fresh = () => /** @type {St} */ ({ list: [], seen: new Array(p.code.length).fill(false) });
  /** @param {St} st @param {number} pc @param {(number|null)[]} caps @param {number} pos */
  const add = (st, pc, caps, pos) => {
    if (pc >= p.code.length || st.seen[pc]) return;
    st.seen[pc] = true;
    const ins = p.code[pc];
    switch (ins.k) {
      case 'jmp': add(st, ins.x, caps, pos); return;
      case 'split': add(st, ins.x, caps, pos); add(st, ins.y, caps, pos); return;
      case 'save': { const c = [...caps]; c[ins.n] = pos; add(st, pc + 1, c, pos); return; }
      case 'bol': if (pos === 0) add(st, pc + 1, caps, pos); return;
      case 'eol': if (pos === n) add(st, pc + 1, caps, pos); return;
      default: st.list.push([pc, caps]);
    }
  };
  /** @type {(number|null)[]|undefined} */
  let m;
  let st = fresh();
  for (let pos = start; ; pos++) {
    if (!m) add(st, 0, new Array(2 * p.groups).fill(null), pos);
    const c = pos < n ? cs[pos] : undefined;
    const next = fresh();
    for (const [pc, caps] of st.list) {
      const ins = p.code[pc];
      if (ins.k === 'done') { m = caps; break; }
      if (ins.k === 'set' && c !== undefined && test(ins.s, c)) add(next, pc + 1, caps, pos + 1);
    }
    if (pos >= n) return m;
    if (next.list.length === 0 && m) return m;
    st = next;
  }
}

const points = (/** @type {string} */ s) => [...s].map(cp);
const text = (/** @type {number[]} */ cs, /** @type {number} */ i, /** @type {number} */ j) => String.fromCodePoint(...cs.slice(i, j));

/** @param {Prog} p @param {string} s */
export const regexTest = (p, s) => search(p, points(s), 0) !== undefined;

/** @param {Prog} p @param {string} s @returns {string|null} */
export function regexFind(p, s) {
  const cs = points(s);
  const m = search(p, cs, 0);
  return m && m[0] !== null && m[1] !== null ? text(cs, m[0], m[1]) : null;
}

/** @param {Prog} p @param {string} s @returns {(string|null)[]|null} */
export function regexCaptures(p, s) {
  const cs = points(s);
  const m = search(p, cs, 0);
  if (!m) return null;
  return Array.from({ length: p.groups }, (_, g) => {
    const i = m[2 * g], j = m[2 * g + 1];
    return i !== null && j !== null ? text(cs, i, j) : null;
  });
}

/** @param {Prog} p @param {string} s @param {string} r */
export function regexReplace(p, s, r) {
  const cs = points(s);
  let out = '';
  let pos = 0;
  for (let fuel = cs.length + 2; fuel > 0; fuel--) {
    const m = search(p, cs, pos);
    if (!m || m[0] === null || m[1] === null) return out + text(cs, pos, cs.length);
    const [i, j] = /** @type {[number, number]} */ ([m[0], m[1]]);
    out += text(cs, pos, i) + r;
    if (j === i) {
      if (j >= cs.length) return out;
      out += text(cs, j, j + 1);
      pos = j + 1;
    } else pos = j;
  }
  return out;
}

// Dates: day numbers and instants in milliseconds (formal/Exegra/Fn/Time.lean).

const MS_PER_DAY = 86400000;
const fdiv = (/** @type {number} */ a, /** @type {number} */ b) => Math.floor(a / b);
const fmod = (/** @type {number} */ a, /** @type {number} */ b) => a - b * Math.floor(a / b);

/** @param {number} y @param {number} m @param {number} d */
export function daysFromCivil(y, m, d) {
  const y2 = m <= 2 ? y - 1 : y;
  const era = fdiv(y2, 400);
  const yoe = y2 - era * 400;
  const doy = fdiv(153 * (m > 2 ? m - 3 : m + 9) + 2, 5) + d - 1;
  const doe = yoe * 365 + fdiv(yoe, 4) - fdiv(yoe, 100) + doy;
  return era * 146097 + doe - 719468;
}

/** @param {number} z @returns {[number, number, number]} */
export function civil(z) {
  const z2 = z + 719468;
  const era = fdiv(z2, 146097);
  const doe = z2 - era * 146097;
  const yoe = fdiv(doe - fdiv(doe, 1460) + fdiv(doe, 36524) - fdiv(doe, 146096), 365);
  const doy = doe - (365 * yoe + fdiv(yoe, 4) - fdiv(yoe, 100));
  const mp = fdiv(5 * doy + 2, 153);
  const d = doy - fdiv(153 * mp + 2, 5) + 1;
  const m = mp < 10 ? mp + 3 : mp - 9;
  return [m <= 2 ? yoe + era * 400 + 1 : yoe + era * 400, m, d];
}

const isLeap = (/** @type {number} */ y) => (fmod(y, 4) === 0 && fmod(y, 100) !== 0) || fmod(y, 400) === 0;
/** @param {number} y @param {number} m */
export const daysInMonth = (y, m) => (m === 2 ? (isLeap(y) ? 29 : 28) : [4, 6, 9, 11].includes(m) ? 30 : 31);

/** @param {number} z */
export const weekday = (z) => fmod(z + 3, 7) + 1;

/** @param {number} z @param {number} n */
export function addMonths(z, n) {
  const [y, m, d] = civil(z);
  const k = y * 12 + (m - 1) + n;
  const y2 = fdiv(k, 12);
  const m2 = fmod(k, 12) + 1;
  return daysFromCivil(y2, m2, Math.min(d, daysInMonth(y2, m2)));
}

/** @param {number} ms @param {number} off */
export const dateOf = (ms, off) => fdiv(ms + off * 60000, MS_PER_DAY);
/** @param {number} z @param {number} off */
export const startOf = (z, off) => z * MS_PER_DAY - off * 60000;

const pad = (/** @type {number} */ k, /** @type {number} */ n) => String(n).padStart(k, '0');
const showYear = (/** @type {number} */ y) => (y >= 0 && y <= 9999 ? pad(4, y) : `${y < 0 ? '-' : '+'}${pad(6, Math.abs(y))}`);

/** @param {number} z */
export function formatDate(z) {
  const [y, m, d] = civil(z);
  return `${showYear(y)}-${pad(2, m)}-${pad(2, d)}`;
}

const DATE = /^(\d{4})-(\d{2})-(\d{2})/;

/** @param {string} s @returns {[number, string]|undefined} */
function readDate(s) {
  const m = DATE.exec(s);
  if (!m) return undefined;
  const [y, mo, d] = [Number(m[1]), Number(m[2]), Number(m[3])];
  if (mo < 1 || mo > 12 || d < 1 || d > daysInMonth(y, mo)) return undefined;
  return [daysFromCivil(y, mo, d), s.slice(10)];
}

/** @param {string} s @returns {{ok: number}|{err: string}} */
export function parseDate(s) {
  const r = readDate(s);
  return r && r[1] === '' ? { ok: r[0] } : { err: `not a date (YYYY-MM-DD): ${s}` };
}

/** @param {string} s @returns {number|undefined} */
function readOffset(s) {
  if (s === 'Z') return 0;
  const m = /^([+-])(\d{2}):(\d{2})$/.exec(s);
  if (!m) return undefined;
  const h = Number(m[2]), mi = Number(m[3]);
  if (h > 23 || mi > 59) return undefined;
  return (m[1] === '+' ? 1 : -1) * (h * 60 + mi);
}

/** @param {string} s @returns {{ok: number}|{err: string}} */
export function parseOffset(s) {
  const o = readOffset(s);
  return o === undefined ? { err: `not an offset (Z, +HH:MM or -HH:MM): ${s}` } : { ok: o === 0 ? 0 : o };
}

/** @param {string} s @returns {{ok: number}|{err: string}} */
export function parseInstant(s) {
  const bad = { err: `not an ISO 8601 instant: ${s}` };
  const r = readDate(s);
  if (!r) return bad;
  const [z, rest] = r;
  if (rest === '') return { ok: z * MS_PER_DAY };
  const m = /^T(\d{2}):(\d{2})(?::(\d{2})(?:\.(\d+))?)?(.*)$/.exec(rest);
  if (!m) return bad;
  const [h, mi] = [Number(m[1]), Number(m[2])];
  if (m[4] !== undefined && m[4].length > 3) return bad;
  const ms = m[3] === undefined ? 0 : Number(m[3]) * 1000 + (m[4] === undefined ? 0 : Number(m[4]) * 10 ** (3 - m[4].length));
  const off = readOffset(m[5]);
  if (off === undefined || h > 23 || mi > 59 || ms >= 60000) return bad;
  return { ok: z * MS_PER_DAY + h * 3600000 + mi * 60000 + ms - off * 60000 };
}

/** @param {number} ms */
export function formatInstant(ms) {
  const z = fdiv(ms, MS_PER_DAY);
  const r = ms - z * MS_PER_DAY;
  return `${formatDate(z)}T${pad(2, fdiv(r, 3600000))}:${pad(2, fdiv(r, 60000) % 60)}:${pad(2, fdiv(r, 1000) % 60)}.${pad(3, r % 1000)}Z`;
}
