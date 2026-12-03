// Renames that keep identity (docs/model-and-format.md, "Identity and spelling"): the references to a member a
// rename rewrites, the mentions it can only report, and the check that a rename changed the element's spellings
// and nothing else. Pure functions of models; the operations in operations.js apply what they return.

import { parseExpr } from './expr.js';
import { identityTable, spellingTable } from './identity.js';
import { FORMS } from './spelling.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/** @typedef {import('./identity.js').Element} Element */
/** @typedef {{path: (string|number)[], value?: any, key?: string}} Edit  a new value at path, or (key) a new name for the member at path */

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v @returns {any[]} */
const list = (v) => (Array.isArray(v) ? v : []);

/**
 * The edit that renames one key of an object at `at`, keeping its value and its place.
 * @param {(string|number)[]} at @param {string} from @param {string} to @param {any} [_value] @returns {Edit[]}
 */
const renameKey = (at, from, to, _value) => [{ path: [...at, from], key: to }];

/**
 * The positions of the references in an expression whose path satisfies `match`, with the segment to replace.
 * @param {string} src @param {(path: string[]) => number} match the index of the segment to replace, or -1
 * @returns {number[]} offsets of the segments, last first
 */
function exprHits(src, match) {
  const parsed = parseExpr(src);
  if (!parsed.ok) return [];
  /** @type {number[]} */
  const hits = [];
  /** @param {any} n */
  const walk = (n) => {
    if (!isObj(n)) return;
    if (n.t === 'ref' && Array.isArray(n.path)) {
      const k = match(n.path);
      if (k >= 0) hits.push(n.pos + n.path.slice(0, k).reduce((s, p) => s + p.length + 1, 0));
      return;
    }
    for (const v of Object.values(n)) if (isObj(v)) walk(v);
  };
  walk(parsed.ast);
  return hits.sort((a, b) => b - a);
}

/** @param {string} src @param {number[]} hits @param {string} from @param {string} to */
const replaceAt = (src, hits, from, to) => hits.reduce((s, pos) => s.slice(0, pos) + to + s.slice(pos + from.length), src);

/**
 * The structured references to a member that renaming it rewrites: names of record fields in keys, unique sets,
 * indexes, reference scopes, row policies, checks, constraint names, the referring records' refersToFields and the
 * storage of the machines held in the record; `event.<field>` in the guards and effects of the transitions on an
 * event and the payload keys of the scenario steps and injected events that deliver it; a machine's variable in
 * its own expressions, `<machine>.<variable>` elsewhere, its set effects and storage.fields; the fields of an error
 * body; a contract's tenantInput. Everything else that names the member is a mention, reported by mentionsOf.
 * @param {Model} model @param {Element} el @param {string} to
 * @returns {Edit[]}
 */
export function memberReferenceEdits(model, el, to) {
  const from = el.name;
  const owner = /** @type {Entity} */ (model.entities.get(el.entity));
  /** @type {Edit[]} */
  const out = [];
  /** @param {(string|number)[]} at @param {any} v */
  const names = (at, v) => {
    if (v === from) out.push({ path: at, value: to });
    else if (Array.isArray(v)) v.forEach((x, i) => { if (x === from) out.push({ path: [...at, i], value: to }); });
  };
  const top = el.member === `${el.prop}/${from}`;
  if (el.entityKind === 'record' && el.prop === 'fields' && top) {
    const d = owner.data;
    const p = owner.path;
    names([...p, 'key'], d.key);
    list(d.unique).forEach((u, i) => names([...p, 'unique', i], u));
    list(d.indexes).forEach((ix, i) => list(ix?.fields).forEach((f, j) => {
      if (f === from) out.push({ path: [...p, 'indexes', i, 'fields', j], value: to });
      else if (isObj(f) && f.field === from) out.push({ path: [...p, 'indexes', i, 'fields', j, 'field'], value: to });
    }));
    list(d.guards).forEach((g, i) => names([...p, 'guards', i, 'fields'], g?.fields));
    list(d.fields).forEach((f, i) => names([...p, 'fields', i, 'referenceScope'], f?.referenceScope));
    const s = isObj(d.storage) ? d.storage : {};
    list(s.rowPolicies).forEach((r, i) => { if (r?.field === from) out.push({ path: [...p, 'storage', 'rowPolicies', i, 'field'], value: to }); });
    list(s.checks).forEach((c, i) => { if (c?.field === from) out.push({ path: [...p, 'storage', 'checks', i, 'field'], value: to }); });
    if (isObj(s.uniqueNames)) {
      for (const [k, v] of Object.entries(s.uniqueNames)) {
        const parts = k.split(',');
        if (parts.includes(from)) out.push(...renameKey([...p, 'storage', 'uniqueNames'], k, parts.map((x) => (x === from ? to : x)).join(','), v));
      }
    }
    for (const r of model.byKind.record ?? []) {
      list(r.data.fields).forEach((f, i) => { if (f?.refersTo === owner.id) names([...r.path, 'fields', i, 'refersToFields'], f.refersToFields); });
    }
    for (const b of model.byKind.behavior ?? []) {
      const bs = isObj(b.data.storage) ? b.data.storage : null;
      if (bs && bs.record === owner.id) {
        names([...b.path, 'storage', 'key'], bs.key);
        if (bs.state === from) out.push({ path: [...b.path, 'storage', 'state'], value: to });
        if (isObj(bs.fields)) for (const [k, v] of Object.entries(bs.fields)) if (v === from) out.push({ path: [...b.path, 'storage', 'fields', k], value: to });
      }
      const inst = isObj(b.data.instances) ? b.data.instances : null;
      if (inst && inst.storedIn === owner.id) names([...b.path, 'instances', 'key'], inst.key);
    }
  } else if (el.entityKind === 'event' && el.prop === 'payload' && top) {
    const on = new Set((model.byKind.transition ?? []).filter((t) => t.data.on === owner.id).map((t) => t.id));
    for (const x of model.exprs) {
      if (!on.has(x.owner)) continue;
      const hits = exprHits(x.src, (path) => (path.length >= 2 && path[0] === 'event' && path[1] === from ? 1 : -1));
      if (hits.length) out.push({ path: x.path, value: replaceAt(x.src, hits, from, to) });
    }
    for (const sc of model.byKind.scenario ?? []) {
      list(sc.data.steps).forEach((st, i) => {
        if (st?.event === owner.id && isObj(st.payload) && Object.hasOwn(st.payload, from)) out.push(...renameKey([...sc.path, 'steps', i, 'payload'], from, to, st.payload[from]));
      });
    }
    for (const f of model.byKind.fault ?? []) {
      if (f.data.event === owner.id && isObj(f.data.payload) && Object.hasOwn(f.data.payload, from)) out.push(...renameKey([...f.path, 'payload'], from, to, f.data.payload[from]));
    }
  } else if (el.entityKind === 'behavior' && el.prop === 'variables' && top) {
    const mine = new Set([owner.id, ...[...model.entities.values()].filter((e) => e.owner === owner.id).map((e) => e.id)]);
    for (const x of model.exprs) {
      const own = mine.has(x.owner);
      const hits = exprHits(x.src, (path) => (own && path.length === 1 && path[0] === from ? 0 : path.length === 2 && path[0] === owner.id && path[1] === from ? 1 : -1));
      if (hits.length) out.push({ path: x.path, value: replaceAt(x.src, hits, from, to) });
    }
    list(owner.data.transitions).forEach((t, i) => list(t?.effects).forEach((ef, j) => {
      if (isObj(ef) && ef.set === from) out.push({ path: [...owner.path, 'transitions', i, 'effects', j, 'set'], value: to });
    }));
    const bs = isObj(owner.data.storage) ? owner.data.storage : null;
    if (bs && isObj(bs.fields) && Object.hasOwn(bs.fields, from)) out.push(...renameKey([...owner.path, 'storage', 'fields'], from, to, bs.fields[from]));
  } else if (el.entityKind === 'type' && el.prop === 'fields' && top) {
    const sys = model.system;
    const body = sys?.data?.generation?.errorBody;
    if (isObj(body) && body.type === owner.id) {
      for (const k of ['code', 'message', 'correlation']) if (body[k] === from) out.push({ path: [...sys.path, 'generation', 'errorBody', k], value: to });
    }
  } else if (el.entityKind === 'contract' && el.prop === 'inputs' && top) {
    if (owner.data.tenantInput === from) out.push({ path: [...owner.path, 'tenantInput'], value: to });
  }
  return out;
}

/**
 * Texts that still name a member after its references are rewritten, which a rename can only report: any string
 * in the member's own entity or in an entity that refers to it containing the old name as a whole word.
 * @param {Model} model @param {Element} el @param {Edit[]} edits the rewrites already made
 * @returns {{entity: string, path: (string|number)[], text: string}[]}
 */
export function mentionsOf(model, el, edits) {
  const done = new Set([JSON.stringify(el.namePath), ...edits.map((e) => JSON.stringify(e.path))]);
  const word = new RegExp(`(^|[^A-Za-z0-9_-])${el.name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}($|[^A-Za-z0-9_-])`);
  const ids = new Set([el.entity, ...model.refs.filter((r) => r.target === el.entity).map((r) => r.from)]);
  /** @type {{entity: string, path: (string|number)[], text: string}[]} */
  const out = [];
  for (const id of ids) {
    const e = model.entities.get(id);
    if (!e || e.kind === 'identity' || (e.owner && ids.has(e.owner))) continue;
    /** @param {any} v @param {(string|number)[]} at */
    const walk = (v, at) => {
      if (typeof v === 'string') {
        if (word.test(v) && !done.has(JSON.stringify(at))) out.push({ entity: e.id, path: at, text: v.length > 120 ? v.slice(0, 117) + '...' : v });
      } else if (Array.isArray(v)) v.forEach((x, i) => walk(x, [...at, i]));
      else if (isObj(v)) for (const [k, x] of Object.entries(v)) walk(x, [...at, k]);
    };
    walk(e.data, e.path);
  }
  return out;
}

/**
 * Whether a rename did what a rename may do: the element keeps its uid and is now at `site`; every derived form
 * of its spelling changed; its targets changed, except those an override keeps (reported as pinned); every other
 * element kept its uid and its spellings, and no element appeared or disappeared.
 * @param {Model} before @param {Model} after @param {string} uid @param {string} site the element's site after
 * @returns {{problems: string[], unchanged: string[], pinned: string[], spellings: Record<string, [string, string]>}}
 */
export function verifyRename(before, after, uid, site) {
  const tb = identityTable(before);
  const ta = identityTable(after);
  const sb = spellingTable(before);
  const sa = spellingTable(after);
  /** @type {string[]} */
  const problems = [];
  const el = ta.bySite.get(site);
  const old = tb.byUid.get(uid)?.[0];
  if (!el || el.uid !== uid) problems.push(`The element at "${site}" does not have identity ${uid} after the rename.`);
  /** @type {string[]} */
  const unchanged = [];
  /** @type {string[]} */
  const pinned = [];
  /** @type {Record<string, [string, string]>} */
  const spellings = {};
  if (el && old) {
    const a = /** @type {any} */ (sa.get(el.site));
    const b = /** @type {any} */ (sb.get(old.site));
    for (const f of FORMS) {
      spellings[f] = [b.forms[f], a.forms[f]];
      if (a.forms[f] === b.forms[f]) unchanged.push(f);
    }
    for (const [t, v] of Object.entries(/** @type {Record<string, string>} */ (b.targets))) {
      spellings[t] = [v, a.targets[t]];
      if (a.targets[t] === v) (a.overridden.includes(t) ? pinned : unchanged).push(t);
    }
  }
  const uidsBefore = new Set(tb.byUid.keys());
  const uidsAfter = new Set(ta.byUid.keys());
  for (const u of uidsBefore) if (!uidsAfter.has(u)) problems.push(`Identity ${u} ("${tb.byUid.get(u)?.[0].site}") is gone after the rename.`);
  for (const u of uidsAfter) if (!uidsBefore.has(u)) problems.push(`Identity ${u} ("${ta.byUid.get(u)?.[0].site}") appeared with the rename.`);
  for (const b of sb.values()) {
    if (b.uid === uid) continue;
    const els = ta.byUid.get(b.uid);
    if (!els || els.length !== 1) continue;
    const a = /** @type {any} */ (sa.get(els[0].site));
    if (JSON.stringify(a.forms) !== JSON.stringify(b.forms) || JSON.stringify(a.targets) !== JSON.stringify(b.targets)) problems.push(`"${b.site}" changed its spelling with the rename.`);
  }
  return { problems, unchanged, pinned, spellings };
}
