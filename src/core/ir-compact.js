// The compact storage encoding of a Spec IR module (docs/ir-compact.md). Lossless: decodeIr(encodeIr(m)) deep-equals
// m with its keys sorted. Types go to a table as shapes with their uids cut out as holes, repeated and oversized
// subtrees go to a node table, both keyed by content hash, and recorded op uids equal to their derived value are
// dropped. One table entry or declaration per line, so a local edit changes a few lines.
// Pure: no DOM, no I/O.

import { sha256Hex } from './sha256.js';
import { declRoots, deriveOpUid } from './spec-ir.js';

export const IR_COMPACT_FORMAT = 'exegra-ir-compact/1';

/** A type shape longer than this is tabled. */
const TYPE_MIN = 24;
/** A subtree seen twice or more and longer than this is tabled. */
const SHARE_MIN = 32;
/** A subtree longer than this is tabled even if seen once, so no line grows without bound. */
const LINE_MAX = 4096;
/** Identity tokens up to this length are kept as text instead of hashed. */
const TOKEN_INLINE = 40;

const UID = /^u-[0-9a-f]{12}$/;
/** @param {any} v @returns {v is Record<string, any>} */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v */
const isType = (v) => isObj(v) && typeof v.k === 'string';
/** @param {string} s */
const esc = (s) => (s.startsWith('^') ? `^${s}` : s);
/** @param {string} s */
const h12 = (s) => sha256Hex(s).slice(0, 12);

/** @param {any} v @returns {any} */
function sortKeys(v) {
  if (Array.isArray(v)) return v.map(sortKeys);
  if (isObj(v)) {
    /** @type {Record<string, any>} */
    const out = {};
    for (const k of Object.keys(v).sort()) out[k] = sortKeys(v[k]);
    return out;
  }
  return v;
}

/**
 * Visit every op under a declaration's roots with its derivation anchor and role path (spec-ir.md 3.3).
 * @param {any} d @param {(o: any, anchor: string, path: string) => void} fn
 */
function eachOp(d, fn) {
  /** @param {any} o @param {string} anchor @param {string} path */
  const visit = (o, anchor, path) => {
    if (!isObj(o)) return;
    fn(o, anchor, path);
    if (typeof o.uid === 'string') { anchor = o.uid; path = ''; }
    const at = (/** @type {string} */ p) => (path ? `${path}/${p}` : p);
    (Array.isArray(o.args) ? o.args : []).forEach((/** @type {any} */ a, /** @type {number} */ i) => { if (isObj(a) && 'op' in a) visit(a, anchor, at(`args/${i}`)); });
    (Array.isArray(o.regions) ? o.regions : []).forEach((/** @type {any} */ r, /** @type {number} */ i) => (isObj(r) && Array.isArray(r.body) ? r.body : []).forEach((/** @type {any} */ b, /** @type {number} */ j) => visit(b, anchor, at(`regions/${i}/body/${j}`))));
  };
  if (isObj(d) && typeof d.uid === 'string') for (const [o, , path] of declRoots(d)) visit(o, d.uid, path);
}

/** @typedef {{tok: string, raw: string, holes?: string[]}} Rec */

/**
 * Encode a module as compact canonical text.
 * @param {any} module @returns {string}
 */
export function encodeIr(module) {
  if (!isObj(module)) throw new Error('A Spec IR module is a JSON object.');
  // Through JSON first, so the module is exactly what would be stored (no undefined members).
  const m = sortKeys(JSON.parse(JSON.stringify(module)));
  const decls = Array.isArray(m.decls) ? m.decls : null;
  if (decls) {
    for (const d of decls) eachOp(d, (o, anchor, path) => {
      if (o.uid === 0) throw new Error(`op at ${path} under ${anchor} has uid 0, which the encoding reserves`);
      if (typeof o.uid === 'string' && o.uid === deriveOpUid(anchor, path)) o.uid = 0;
    });
    delete m.decls;
  }

  /** Normal-mode records and shape records, by object identity. */
  const norm = new Map();
  const shape = new Map();
  /** Occurrences of each normal-mode identity. @type {Map<string, number>} */
  const count = new Map();

  /** @param {string} raw @param {string} kind */
  const tokOf = (raw, kind) => (raw.length <= TOKEN_INLINE ? raw : `#${h12(kind + raw)}`);

  /** A shape's identity token; collects the uids cut out of it, in reading order. @param {any} v @returns {string} */
  const shapeTok = (v) => {
    if (typeof v === 'string') return UID.test(v) ? '"^"' : JSON.stringify(esc(v));
    if (v === null || typeof v !== 'object') return JSON.stringify(v);
    const done = shape.get(v);
    if (done) return done.tok;
    /** @type {string[]} */
    const holes = [];
    /** @param {any} x */
    const kid = (x) => {
      const t = shapeTok(x);
      if (typeof x === 'string' && UID.test(x)) holes.push(x.slice(2));
      else if (x !== null && typeof x === 'object') for (const h of shape.get(x).holes) holes.push(h);
      return t;
    };
    const raw = Array.isArray(v) ? `[${v.map(kid).join(',')}]` : `{${Object.keys(v).map((k) => `${JSON.stringify(k)}:${kid(v[k])}`).join(',')}}`;
    const tok = tokOf(raw, 't');
    shape.set(v, { tok, raw, holes });
    return tok;
  };

  /** @param {any} v @returns {string} */
  const normTok = (v) => {
    if (typeof v === 'string') return JSON.stringify(esc(v));
    if (v === null || typeof v !== 'object') return JSON.stringify(v);
    if (isType(v)) {
      shapeTok(v);
      const s = shape.get(v);
      return `I${s.tok}${s.holes.join('')}`;
    }
    const raw = Array.isArray(v) ? `[${v.map(normTok).join(',')}]` : `{${Object.keys(v).map((k) => `${JSON.stringify(k)}:${normTok(v[k])}`).join(',')}}`;
    const tok = tokOf(raw, 'n');
    norm.set(v, { tok, raw });
    count.set(tok, (count.get(tok) ?? 0) + 1);
    return tok;
  };

  normTok(m);
  if (decls) decls.forEach(normTok);

  /** Table entries: text and direct refs. @type {Map<string, {text: string, refs: string[]}>} */
  const types = new Map();
  const nodes = new Map();
  /** @param {Map<string, {text: string, refs: string[]}>} table @param {string} key @param {string} text @param {string[]} refs */
  const put = (table, key, text, refs) => {
    const had = table.get(key);
    if (had && had.text !== text) throw new Error(`content hash collision on ${key}`);
    if (!had) table.set(key, { text, refs });
  };
  /** Emitted shapes and nodes by object identity: text, refs, and the table key when tabled. */
  const shapeOut = new Map();
  const normOut = new Map();

  /** @param {any} v @returns {{text: string, refs: string[], key?: string}} */
  const emitShape = (v) => {
    const done = shapeOut.get(v);
    if (done) return done;
    /** @type {string[]} */
    const refs = [];
    /** @param {any} x */
    const kid = (x) => {
      if (typeof x === 'string') return UID.test(x) ? '"^"' : JSON.stringify(esc(x));
      if (x === null || typeof x !== 'object') return JSON.stringify(x);
      const e = emitShape(x);
      if (e.key) { refs.push(e.key); return `"^${e.key}"`; }
      refs.push(...e.refs);
      return e.text;
    };
    const text = Array.isArray(v) ? `[${v.map(kid).join(',')}]` : `{${Object.keys(v).map((k) => `${JSON.stringify(k)}:${kid(v[k])}`).join(',')}}`;
    /** @type {{text: string, refs: string[], key?: string}} */
    const out = { text, refs };
    if (isType(v) && text.length > TYPE_MIN) {
      out.key = h12(`t${shape.get(v).raw}`);
      put(types, out.key, text, refs);
    }
    shapeOut.set(v, out);
    return out;
  };

  /** @param {any} v @param {boolean} root @returns {{text: string, refs: string[], key?: string}} */
  const emitNorm = (v, root) => {
    const done = normOut.get(v);
    if (done) return done;
    /** @type {string[]} */
    const refs = [];
    /** @param {any} x */
    const kid = (x) => {
      if (typeof x === 'string') return JSON.stringify(esc(x));
      if (x === null || typeof x !== 'object') return JSON.stringify(x);
      if (isType(x)) {
        const e = emitShape(x);
        if (e.key) { refs.push(e.key); return `"^${e.key}${shape.get(x).holes.length ? `:${shape.get(x).holes.join('')}` : ''}"`; }
      }
      const e = emitNorm(x, false);
      if (e.key) { refs.push(e.key); return `"^${e.key}"`; }
      refs.push(...e.refs);
      return e.text;
    };
    const text = Array.isArray(v) ? `[${v.map(kid).join(',')}]` : `{${Object.keys(v).map((k) => `${JSON.stringify(k)}:${kid(v[k])}`).join(',')}}`;
    /** @type {{text: string, refs: string[], key?: string}} */
    const out = { text, refs };
    const r = norm.get(v);
    // A small type that stays inline is emitted in normal mode and has no record of its own.
    if (!root && r && (text.length > LINE_MAX || (text.length > SHARE_MIN && /** @type {number} */ (count.get(r.tok)) > 1))) {
      out.key = h12(`n${r.raw}`);
      put(nodes, out.key, text, refs);
    }
    normOut.set(v, out);
    return out;
  };

  const head = emitNorm(m, true);
  const body = decls ? decls.map((d) => emitNorm(d, true)) : [];

  // Tables in order of first reference, reading the document top down.
  /** @type {string[]} */
  const order = [];
  const seen = new Set();
  const queue = [...head.refs, ...body.flatMap((b) => b.refs)];
  for (let i = 0; i < queue.length; i++) {
    const k = queue[i];
    if (seen.has(k)) continue;
    seen.add(k);
    order.push(k);
    queue.push(.../** @type {{refs: string[]}} */ (types.get(k) ?? nodes.get(k)).refs);
  }
  /** @param {Map<string, {text: string}>} table */
  const block = (table) => {
    const rows = order.filter((k) => table.has(k)).map((k) => `"${k}":${/** @type {{text: string}} */ (table.get(k)).text}`);
    return rows.length ? `{\n${rows.join(',\n')}\n}` : '{}';
  };
  const declBlock = decls ? `,\n"decls":${body.length ? `[\n${body.map((b) => b.text).join(',\n')}\n]` : '[]'}` : '';
  return `{"format":${JSON.stringify(IR_COMPACT_FORMAT)},\n"module":${head.text}${declBlock},\n"nodes":${block(nodes)},\n"types":${block(types)}}\n`;
}

/** Whether a parsed document is in the compact encoding. @param {any} doc */
export const isCompactIr = (doc) => isObj(doc) && doc.format === IR_COMPACT_FORMAT;

/**
 * Decode compact text (or its parsed document) back to the module.
 * @param {string|any} input @returns {any}
 */
export function decodeIr(input) {
  const doc = typeof input === 'string' ? JSON.parse(input) : input;
  if (!isCompactIr(doc)) throw new Error(`not an ${IR_COMPACT_FORMAT} document`);
  const types = isObj(doc.types) ? doc.types : {};
  const nodes = isObj(doc.nodes) ? doc.nodes : {};
  const has = (/** @type {any} */ t, /** @type {string} */ k) => Object.prototype.hasOwnProperty.call(t, k);

  /** @param {any} v @param {{q: string, i: number}} fill @returns {any} */
  const shapeOf = (v, fill) => {
    if (typeof v === 'string') {
      if (!v.startsWith('^')) return v;
      if (v.startsWith('^^')) return v.slice(1);
      if (v === '^') {
        if (fill.i + 12 > fill.q.length) throw new Error('a type has more holes than fillers');
        const u = `u-${fill.q.slice(fill.i, fill.i + 12)}`;
        fill.i += 12;
        return u;
      }
      const k = v.slice(1);
      if (!has(types, k)) throw new Error(`unknown type ${k}`);
      return shapeOf(types[k], fill);
    }
    if (Array.isArray(v)) return v.map((x) => shapeOf(x, fill));
    if (isObj(v)) return Object.fromEntries(Object.keys(v).map((k) => [k, shapeOf(v[k], fill)]));
    return v;
  };

  /** @param {any} v @returns {any} */
  const normOf = (v) => {
    if (typeof v === 'string') {
      if (!v.startsWith('^')) return v;
      if (v.startsWith('^^')) return v.slice(1);
      const colon = v.indexOf(':');
      const k = colon < 0 ? v.slice(1) : v.slice(1, colon);
      if (has(types, k)) {
        const fill = { q: colon < 0 ? '' : v.slice(colon + 1), i: 0 };
        if (fill.q.length % 12 || !/^[0-9a-f]*$/.test(fill.q)) throw new Error(`bad fillers on ${k}`);
        const t = shapeOf(types[k], fill);
        if (fill.i !== fill.q.length) throw new Error(`type ${k} has fewer holes than fillers`);
        return t;
      }
      if (colon < 0 && has(nodes, k)) return normOf(nodes[k]);
      throw new Error(`unknown reference ${v}`);
    }
    if (Array.isArray(v)) return v.map(normOf);
    if (isObj(v)) return Object.fromEntries(Object.keys(v).map((k) => [k, normOf(v[k])]));
    return v;
  };

  const m = normOf(doc.module);
  if (Array.isArray(doc.decls)) {
    const decls = doc.decls.map(normOf);
    for (const d of decls) eachOp(d, (o, anchor, path) => { if (o.uid === 0) o.uid = deriveOpUid(anchor, path); });
    /** @type {Record<string, any>} */
    const out = {};
    for (const k of [...Object.keys(m), 'decls'].sort()) out[k] = k === 'decls' ? decls : m[k];
    return out;
  }
  return m;
}

/** Read stored module text in either encoding. @param {string} text */
export function readStoredIr(text) {
  const doc = JSON.parse(text);
  return isCompactIr(doc) ? decodeIr(doc) : doc;
}

/** Canonical text: sorted keys, two-space indent, trailing newline (the pretty view). @param {any} module */
export const canonicalIrText = (module) => `${JSON.stringify(sortKeys(module), null, 2)}\n`;

/**
 * Where a module's bytes go, in canonical, minified and compact form.
 * @param {any} module @param {string} [compact] the encoded text, if already made
 */
export function irStats(module, compact) {
  const text = compact ?? encodeIr(module);
  const doc = JSON.parse(text);
  const min = JSON.stringify(module);
  let typeBytes = 0, uidCount = 0, keyBytes = 0, objects = 0;
  /** @param {any} v @param {boolean} inType */
  const walk = (v, inType) => {
    if (typeof v === 'string') { if (UID.test(v)) uidCount++; return; }
    if (v === null || typeof v !== 'object') return;
    objects++;
    if (!inType && isType(v)) { typeBytes += JSON.stringify(v).length; inType = true; }
    if (Array.isArray(v)) for (const x of v) walk(x, inType);
    else for (const k of Object.keys(v)) { keyBytes += JSON.stringify(k).length + 1; walk(v[k], inType); }
  };
  walk(module, false);
  let holes = 0;
  for (const t of Object.values(doc.types ?? {})) holes += (JSON.stringify(t).match(/"\^"/g) ?? []).length;
  return {
    canonicalBytes: utf8Bytes(canonicalIrText(module)),
    minifiedBytes: utf8Bytes(min),
    compactBytes: utf8Bytes(text),
    minified: { typeBytes, uidBytes: uidCount * 16, keyBytes, objects },
    compact: { types: Object.keys(doc.types ?? {}).length, nodes: Object.keys(doc.nodes ?? {}).length, holes, lines: text.split('\n').length - 1, longestLine: Math.max(...text.split('\n').map((l) => l.length)) },
  };
}

/** @param {string} s */
export const utf8Bytes = (s) => new TextEncoder().encode(s).length;
