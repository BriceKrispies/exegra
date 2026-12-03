// The realisation ledger: every output path once, with its producer (generated, hand-realised or unowned) and a
// content hash. It lives beside the specification, not in it, so regenerating code never moves the semantic hash.

import { resolveElement } from './identity.js';
import { HAND_KIND, normalPath, relativePathProblem } from './hand-code.js';
import { findUnlifted } from './unlifted.js';

/** @typedef {import('./types.js').Model} Model */

export const LEDGER_VERSION = '0.1';
const HASH_RE = /^sha256:[0-9a-f]{64}$/;

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);

/**
 * @typedef {{code: string, severity: 'error'|'warning', message: string, path?: string, entry?: number}} LedgerFinding
 * @typedef {{path: string, producer: 'unowned' | {generated: string} | {hand: string}, hash: string}} LedgerEntry
 */

/**
 * The problems of a ledger document against a model, and its entries when it is well-formed.
 * @param {Model} model @param {any} doc
 * @returns {{entries: LedgerEntry[], findings: LedgerFinding[]}}
 */
export function checkLedger(model, doc) {
  /** @type {LedgerFinding[]} */
  const findings = [];
  /** @param {string} code @param {string} message @param {number} [entry] @param {string} [path] */
  const err = (code, message, entry, path) => findings.push({ code, severity: 'error', message, ...(entry !== undefined ? { entry } : {}), ...(path !== undefined ? { path } : {}) });
  if (!isObj(doc) || doc.ledger !== LEDGER_VERSION || !Array.isArray(doc.entries)) {
    err('ledger.format', `A ledger is {"ledger": "${LEDGER_VERSION}", "entries": [{path, producer, hash}]}.`);
    return { entries: [], findings };
  }
  /** @type {LedgerEntry[]} */
  const entries = [];
  /** @type {Map<string, number>} */
  const seen = new Map();
  doc.entries.forEach((/** @type {any} */ e, /** @type {number} */ i) => {
    if (!isObj(e) || typeof e.path !== 'string') { err('ledger.format', `Entry ${i} has no path.`, i); return; }
    const path = normalPath(e.path);
    const bad = relativePathProblem(path);
    if (bad) err('ledger.format', `Entry ${i}: path "${e.path}" ${bad}.`, i, path);
    if (!HASH_RE.test(String(e.hash))) err('ledger.format', `Entry ${i} (${path}): hash ${JSON.stringify(e.hash)} is not "sha256:" and 64 lower-case hex digits.`, i, path);
    const p = e.producer;
    const ok = p === 'unowned' || (isObj(p) && Object.keys(p).length === 1 && (typeof p.generated === 'string' || typeof p.hand === 'string'));
    if (!ok) { err('ledger.format', `Entry ${i} (${path}): producer is "unowned", {"generated": uid} or {"hand": uid}.`, i, path); return; }
    if (seen.has(path)) err('ledger.claimed-twice', `${path} is listed by entries ${seen.get(path)} and ${i}; every output path is claimed exactly once.`, i, path);
    else seen.set(path, i);
    entries.push({ path, producer: p, hash: String(e.hash) });
  });
  const hands = (model.byKind[HAND_KIND] ?? []).map((h) => ({ id: h.id, path: normalPath(String(h.data.path)), implements: Array.isArray(h.data.implements) ? h.data.implements : [] }));
  entries.forEach((e) => {
    const i = /** @type {number} */ (seen.get(e.path));
    if (e.producer === 'unowned') return;
    const uid = 'generated' in e.producer ? e.producer.generated : e.producer.hand;
    const el = resolveElement(model, uid);
    if (!el) { err('ledger.producer', `${e.path}: producer ${uid} is not the uid of an element.`, i, e.path); return; }
    if ('hand' in e.producer) {
      const h = hands.find((x) => x.path === e.path);
      if (!h) err('ledger.hand-mismatch', `${e.path} is hand-realised by "${el.site}", but no hand file of the specification has that path.`, i, e.path);
      else if (!h.implements.some((/** @type {string} */ x) => x === uid || x === el.site)) err('ledger.hand-mismatch', `${e.path} is hand-realised by "${el.site}", but hand file "${h.id}" does not implement it.`, i, e.path);
    }
  });
  for (const h of hands) {
    const e = entries.find((x) => x.path === h.path);
    if (!e || e.producer === 'unowned' || !('hand' in e.producer)) err('ledger.hand-unlisted', `Hand file "${h.id}" (${h.path}) is not in the ledger as hand-realised.`, undefined, h.path);
  }
  return { entries, findings };
}

/**
 * Drift of a working tree against the ledger and the hand files of a model.
 * @param {Model} model @param {LedgerEntry[]} entries
 * @param {{hashOf: (path: string) => string|null, list?: string[]}} tree hashOf gives "sha256:..." of a file or null when absent;
 *   list, the files under the scanned directories
 * @returns {LedgerFinding[]}
 */
export function driftOf(model, entries, tree) {
  /** @type {LedgerFinding[]} */
  const out = [];
  /** @param {string} code @param {string} message @param {string} path */
  const warn = (code, message, path) => out.push({ code, severity: 'warning', message, path });
  for (const e of entries) {
    const h = tree.hashOf(e.path);
    if (h === null) warn('ledger.missing', `${e.path} is in the ledger but not in the tree.`, e.path);
    else if (h !== e.hash) warn('ledger.drift', `${e.path} has changed since the ledger was written (${e.producer === 'unowned' ? 'unowned' : 'generated' in e.producer ? 'generated: regenerate it, or move the change into the specification' : 'hand-realised: re-import its references'}).`, e.path);
  }
  for (const hf of model.byKind[HAND_KIND] ?? []) {
    const path = normalPath(String(hf.data.path));
    const h = tree.hashOf(path);
    if (h !== null && h !== hf.data.hash) warn('hand.drift', `Hand file "${hf.id}" (${path}) no longer has the hash the specification records: re-import its references and record the new hash.`, path);
  }
  for (const { value: m } of findUnlifted(model).markers) {
    const p = typeof m.anchor?.path === 'string' ? normalPath(m.anchor.path) : null;
    if (p && tree.hashOf(p) === null) warn('unlifted.missing', `The code unlifted marker "${m.unlifted}" anchors is gone: ${p} is not in the tree.`, p);
  }
  if (tree.list) {
    const listed = new Set(entries.map((e) => e.path));
    for (const f of tree.list) if (!listed.has(normalPath(f))) warn('ledger.unlisted', `${normalPath(f)} is in a scanned directory but in no ledger entry.`, normalPath(f));
  }
  return out;
}

/** The content hash a ledger and a hand file record: SHA-256 of the text with CRLF line breaks read as LF. @param {string} text @param {(t: string) => string} sha256Hex */
export function contentHash(text, sha256Hex) {
  return 'sha256:' + sha256Hex(text.replace(/\r\n/g, '\n'));
}
