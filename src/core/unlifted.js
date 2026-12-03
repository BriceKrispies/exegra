// Unlifted markers: a slot whose target-language code an importer could not lift into the model holds a marker that
// anchors that code outside the specification. A marker is a pending item, never a checked fact.

import { relativePathProblem } from './hand-code.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/** @typedef {import('./types.js').Diagnostic} Diagnostic */

/** Marker kinds and what the code they stand for yields. */
export const UNLIFTED_KINDS = Object.freeze({ condition: 'boolean', expression: 'value' });
const KEYS = ['unlifted', 'kind', 'reason', 'anchor'];
const ANCHOR_KEYS = ['path', 'locator', 'hash'];
const HASH_RE = /^sha256:[0-9a-f]{64}$/;

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v @returns {boolean} */
export const isUnlifted = (v) => isObj(v) && typeof v.unlifted === 'string';

// Slots inside values the meta-model types as any, which a property definition cannot mark.
const ANY_SLOTS = [{ kind: 'record', test: (/** @type {(string|number)[]} */ p) => p.length === 5 && p[0] === 'indexes' && p[2] === 'fields' && p[4] === 'expression', slot: 'expression' }];

/**
 * @typedef {{entity: Entity, path: (string|number)[], value: any, slot: string|null}} Found
 * slot: the kind the position accepts, or null where no lifted value can go
 */

/**
 * Every marker in the model and every raw text left in a slot that accepts one.
 * @param {Model} model @returns {{markers: Found[], raw: Found[]}}
 */
export function findUnlifted(model) {
  /** @type {Found[]} */ const markers = [];
  /** @type {Found[]} */ const raw = [];
  const metaOf = (/** @type {string} */ kind) => /** @type {any} */ (model.meta.entities)[kind]?.properties ?? {};
  /** @param {Entity} e @param {any} def @param {any} v @param {(string|number)[]} p */
  const walk = (e, def, v, p) => {
    const slot = typeof def?.unlifted === 'string' ? def.unlifted : null;
    if (isUnlifted(v)) {
      const any = ANY_SLOTS.find((s) => s.kind === e.kind && s.test(p));
      markers.push({ entity: e, path: p, value: v, slot: slot ?? any?.slot ?? null });
      return;
    }
    if (slot && (typeof v === 'string' || def.type === 'map')) {
      if (typeof v === 'string') { if (v.trim()) raw.push({ entity: e, path: p, value: v, slot }); return; }
    }
    const t = def?.type;
    if (Array.isArray(v)) v.forEach((x, i) => walk(e, t === 'list' ? def.items : undefined, x, [...p, i]));
    else if (isObj(v)) {
      for (const [k, x] of Object.entries(v)) {
        const fd = t === 'object' ? def.fields?.[k] : t === 'map' && slot ? { type: 'text', unlifted: slot } : undefined;
        if (fd?.type === 'entities') continue;
        walk(e, fd, x, [...p, k]);
      }
    } else if (typeof v === 'string' && !def) {
      const any = ANY_SLOTS.find((s) => s.kind === e.kind && s.test(p));
      if (any && v.trim()) raw.push({ entity: e, path: p, value: v, slot: any.slot });
    }
  };
  for (const e of model.entities.values()) {
    const props = metaOf(e.kind);
    for (const [k, v] of Object.entries(e.data ?? {})) {
      if (props[k]?.type === 'entities') continue;
      walk(e, props[k], v, [k]);
    }
  }
  return { markers, raw };
}

/**
 * unlifted.format, unlifted.slot, unlifted.kind, unlifted.duplicate, and unlifted.pending (a warning per marker).
 * @param {Model} model @returns {Diagnostic[]}
 */
export function checkUnlifted(model) {
  const { markers } = findUnlifted(model);
  /** @type {Diagnostic[]} */ const out = [];
  /** @type {Map<string, string>} */ const seen = new Map();
  for (const { entity: e, path, value: m, slot } of markers) {
    const where = `${e.id}/${path.join('/')}`;
    /** @param {string} code @param {string} message @param {(string|number)[]} [at] @param {'error'|'warning'} [severity] */
    const report = (code, message, at = [], severity = 'error') => out.push({ code, severity, message, entityId: e.id, loc: e.loc, path: [...e.path, ...path, ...at] });
    const extra = Object.keys(m).filter((k) => !KEYS.includes(k));
    if (!m.unlifted.trim()) report('unlifted.format', `The unlifted marker at ${where} has an empty id.`, ['unlifted']);
    if (extra.length) report('unlifted.format', `The unlifted marker "${m.unlifted}" has ${extra.map((k) => `"${k}"`).join(', ')}; a marker is {unlifted, kind, reason, anchor}.`);
    if (!Object.hasOwn(UNLIFTED_KINDS, m.kind)) report('unlifted.format', `The unlifted marker "${m.unlifted}" has kind ${JSON.stringify(m.kind)}; it is one of ${Object.keys(UNLIFTED_KINDS).join(', ')}.`, ['kind']);
    if (!(typeof m.reason === 'string' && m.reason.trim())) report('unlifted.format', `The unlifted marker "${m.unlifted}" states no reason.`, ['reason']);
    const a = m.anchor;
    if (!isObj(a)) report('unlifted.format', `The unlifted marker "${m.unlifted}" has no anchor {path, locator, hash}.`, ['anchor']);
    else {
      const ax = Object.keys(a).filter((k) => !ANCHOR_KEYS.includes(k));
      if (ax.length) report('unlifted.format', `The anchor of unlifted marker "${m.unlifted}" has ${ax.map((k) => `"${k}"`).join(', ')}; an anchor is {path, locator, hash}.`, ['anchor']);
      const bad = typeof a.path === 'string' ? relativePathProblem(a.path) : 'is missing';
      if (bad) report('unlifted.format', `The anchor path of unlifted marker "${m.unlifted}" ${bad}.`, ['anchor', 'path']);
      if (!(typeof a.locator === 'string' && a.locator.trim())) report('unlifted.format', `The anchor of unlifted marker "${m.unlifted}" states no locator.`, ['anchor', 'locator']);
      if (!HASH_RE.test(String(a.hash))) report('unlifted.format', `The anchor hash of unlifted marker "${m.unlifted}" is not "sha256:" and 64 lower-case hex digits.`, ['anchor', 'hash']);
    }
    if (seen.has(m.unlifted)) report('unlifted.duplicate', `Unlifted markers at ${seen.get(m.unlifted)} and ${where} have one id "${m.unlifted}".`, ['unlifted']);
    else seen.set(m.unlifted, where);
    if (slot === null) { report('unlifted.slot', `The unlifted marker "${m.unlifted}" is at ${where}, where no lifted value can go.`); continue; }
    const yields = /** @type {any} */ (UNLIFTED_KINDS)[m.kind];
    const wants = /** @type {any} */ (UNLIFTED_KINDS)[slot];
    if (yields && yields !== wants) report('unlifted.kind', `The unlifted marker "${m.unlifted}" at ${where} is ${m.kind === 'expression' ? 'an' : 'a'} ${m.kind} (it yields a ${yields}); the slot takes a ${slot}, which yields a ${wants}.`, ['kind']);
    report('unlifted.pending', `${where} is unlifted (${m.kind}: ${m.reason}); it is code at ${isObj(a) ? a.path : '?'} that nothing checks until it is lifted.`, [], 'warning');
  }
  return out;
}

/**
 * The backlog: markers grouped by kind, then reason, with counts, and the raw texts that could become markers.
 * @param {Model} model
 */
export function unliftedBacklog(model) {
  const { markers, raw } = findUnlifted(model);
  /** @type {Map<string, Map<string, any[]>>} */
  const byKind = new Map();
  for (const f of markers) {
    const k = String(f.value.kind), r = String(f.value.reason ?? '');
    if (!byKind.has(k)) byKind.set(k, new Map());
    const m = /** @type {Map<string, any[]>} */ (byKind.get(k));
    if (!m.has(r)) m.set(r, []);
    m.get(r)?.push({ id: f.value.unlifted, at: `${f.entity.id}/${f.path.join('/')}`, slot: f.slot, anchor: f.value.anchor });
  }
  const kinds = [...byKind].map(([kind, rs]) => ({
    kind, count: [...rs.values()].reduce((n, xs) => n + xs.length, 0),
    reasons: [...rs].map(([reason, items]) => ({ reason, count: items.length, markers: items })).sort((a, b) => b.count - a.count || a.reason.localeCompare(b.reason)),
  })).sort((a, b) => b.count - a.count || a.kind.localeCompare(b.kind));
  return {
    total: markers.length, kinds,
    raw: { count: raw.length, slots: raw.map((f) => ({ at: `${f.entity.id}/${f.path.join('/')}`, slot: f.slot })) },
  };
}
