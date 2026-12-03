// Model revisions: ordered change sets over the stored-data schema (records and types and their members), keyed by
// uid so a rename stays a rename. Replaying every revision from nothing must give the current schema.

import { identityTable, collectionsOf } from './identity.js';
import { memberReferenceEdits } from './rename.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/** @typedef {import('./types.js').Diagnostic} Diagnostic */

export const REVISION_KIND = 'revision';
/** The entity kinds whose elements hold stored data. */
export const SCHEMA_KINDS = Object.freeze(['record', 'type']);
export const STEP_OPS = Object.freeze(['add', 'remove', 'rename', 'retype', 'change']);
export const EFFECTS = Object.freeze(['additive', 'destructive', 'needs-backfill', 'rename', 'none']);
// Text and bookkeeping that never changes what is stored.
const IGNORED = new Set(['id', 'name', 'description', 'doc', 'notes', 'label', 'purpose', 'changes', 'schemaVersion', 'examples']);
const WIDENINGS = new Set(['i8>i16', 'i8>i32', 'i8>i64', 'i16>i32', 'i16>i64', 'i32>i64', 'u8>u16', 'u8>u32', 'u8>u64', 'u16>u32', 'u16>u64', 'u32>u64', 'f32>f64', 'u8>i16', 'u16>i32', 'u32>i64']);

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v @returns {any[]} */
const list = (v) => (Array.isArray(v) ? v : []);

/**
 * @typedef {{kind: string, parent: string|null, name: string, attrs: Record<string, any>}} SchemaEntry
 * @typedef {Map<string, SchemaEntry>} Schema uid -> entry
 */

/** A deterministic JSON text of a value, object keys sorted. @param {any} v @returns {string} */
export function canonical(v) {
  if (Array.isArray(v)) return `[${v.map(canonical).join(',')}]`;
  if (isObj(v)) return `{${Object.keys(v).sort().map((k) => `${JSON.stringify(k)}:${canonical(v[k])}`).join(',')}}`;
  return JSON.stringify(v ?? null);
}

/**
 * The schema of a model: every element of a record or a type with its kind, parent uid, name and the properties that
 * shape stored data. Names of members and ids of entities inside those properties are written as @uid, so a rename
 * changes only the renamed element's name.
 * @param {Model} model @returns {Schema}
 */
export function schemaOf(model) {
  const t = identityTable(model);
  const inScope = t.elements.filter((e) => SCHEMA_KINDS.includes(e.entityKind));
  const uidOfId = (/** @type {string} */ id) => t.bySite.get(id)?.uid;
  /** @type {Map<string, string>} path text -> @uid of the member named there */
  const named = new Map();
  for (const el of inScope) {
    if (el.member === null) continue;
    for (const e of memberReferenceEdits(model, el, el.name)) if (e.key === undefined) named.set(JSON.stringify(e.path), '@' + el.uid);
  }
  for (const r of model.refs) {
    const u = uidOfId(r.target);
    if (u) named.set(JSON.stringify(r.path), '@' + u);
  }
  /** @type {Schema} */
  const out = new Map();
  for (const el of inScope) {
    const skip = ownCollections(model.meta, el).map((at) => at.join('.'));
    /** @type {Record<string, any>} */
    const attrs = {};
    const data = el.data;
    if (isObj(data)) {
      for (const [k, v] of Object.entries(data)) {
        if (IGNORED.has(k) || skip.includes(k)) continue;
        attrs[k] = tokenise(drop(v, k, skip), [...el.path, k], named, k === 'type' || k === 'of' ? uidOfId : null);
      }
    }
    out.set(el.uid, { kind: el.member === null ? el.entityKind : `${el.entityKind}.${el.prop}`, parent: el.parent ?? null, name: el.name, attrs });
  }
  return out;
}

/**
 * The paths, inside an element's data, of the member collections it holds.
 * @param {any} meta @param {import('./identity.js').Element} el @returns {string[][]}
 */
function ownCollections(meta, el) {
  let cols = collectionsOf(meta, el.entityKind);
  if (el.member !== null) {
    const segs = el.member.split('/');
    for (let i = 0; i + 1 < segs.length; i += 2) cols = cols.find((c) => c.prop === segs[i])?.nested ?? [];
  }
  return cols.map((c) => c.at);
}

/** An object property with the collections under it left out. @param {any} v @param {string} key @param {string[]} skip */
function drop(v, key, skip) {
  if (!isObj(v)) return v;
  const inner = skip.filter((s) => s.startsWith(key + '.')).map((s) => s.slice(key.length + 1));
  if (!inner.length) return v;
  return Object.fromEntries(Object.entries(v).filter(([k]) => !inner.includes(k)).map(([k, x]) => [k, drop(x, k, inner)]));
}

/**
 * @param {any} v @param {(string|number)[]} at @param {Map<string, string>} named
 * @param {((id: string) => string|undefined)|null} typeIds rewrites ids inside a type expression
 * @returns {any}
 */
function tokenise(v, at, named, typeIds) {
  const hit = named.get(JSON.stringify(at));
  if (hit !== undefined && typeof v === 'string') return hit;
  if (typeof v === 'string' && typeIds) return v.replace(/[a-z][a-z0-9-]*/g, (w) => { const u = typeIds(w); return u ? '@' + u : w; });
  if (Array.isArray(v)) return v.map((x, i) => tokenise(x, [...at, i], named, typeIds));
  if (isObj(v)) return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, tokenise(x, [...at, k], named, typeIds)]));
  return v;
}

/**
 * Apply one step to a schema, or say why it does not apply. Pure: the schema given is not changed.
 * @param {Schema} s @param {any} step @returns {{ok: true, schema: Schema} | {ok: false, reason: string}}
 */
export function applyStep(s, step) {
  const fail = (/** @type {string} */ reason) => /** @type {{ok: false, reason: string}} */ ({ ok: false, reason });
  if (!isObj(step) || !STEP_OPS.includes(step.op)) return fail(`a step is {op: ${STEP_OPS.join(' | ')}, element, ...}`);
  const uid = step.element;
  if (typeof uid !== 'string') return fail('it names no element');
  const cur = s.get(uid);
  const next = new Map(s);
  switch (step.op) {
    case 'add': {
      if (cur) return fail(`${uid} already exists (as "${cur.name}")`);
      if (typeof step.kind !== 'string' || typeof step.name !== 'string') return fail('an add states kind and name');
      const parent = step.parent ?? null;
      if (parent !== null && !s.has(parent)) return fail(`its parent ${parent} does not exist`);
      next.set(uid, { kind: step.kind, parent, name: step.name, attrs: isObj(step.attrs) ? structuredClone(step.attrs) : {} });
      return { ok: true, schema: next };
    }
    case 'remove': {
      if (!cur) return fail(`${uid} does not exist`);
      const child = [...s].find(([, e]) => e.parent === uid);
      if (child) return fail(`"${cur.name}" still holds "${child[1].name}" (${child[0]})`);
      next.delete(uid);
      return { ok: true, schema: next };
    }
    case 'rename': {
      if (!cur) return fail(`${uid} does not exist`);
      if (cur.name !== step.from) return fail(`it is named "${cur.name}", not "${step.from}"`);
      if (typeof step.to !== 'string' || step.to === step.from) return fail('a rename states a new name in "to"');
      next.set(uid, { ...cur, name: step.to });
      return { ok: true, schema: next };
    }
    case 'retype':
    case 'change': {
      if (!cur) return fail(`${uid} does not exist`);
      const prop = step.op === 'retype' ? 'type' : step.property;
      if (typeof prop !== 'string' || (step.op === 'change' && prop === 'type')) return fail(step.op === 'change' ? 'a change names a property other than type (a retype changes the type)' : 'unreachable');
      if (canonical(cur.attrs[prop]) !== canonical(step.from)) return fail(`its ${prop} is ${canonical(cur.attrs[prop])}, not ${canonical(step.from)}`);
      if (canonical(step.from) === canonical(step.to)) return fail(`it changes nothing`);
      const attrs = { ...cur.attrs };
      if (step.to === undefined || step.to === null) delete attrs[prop];
      else attrs[prop] = structuredClone(step.to);
      next.set(uid, { ...cur, attrs });
      return { ok: true, schema: next };
    }
  }
  return fail('unknown op');
}

/**
 * The step that undoes `step` applied to `s`: a remove is undone from the entry `s` held, so null when it held none.
 * @param {Schema} s the schema before the step @param {any} step
 */
export function inverseStep(s, step) {
  const cur = s.get(step.element);
  switch (step.op) {
    case 'add': return { op: 'remove', element: step.element };
    case 'remove': return cur ? { op: 'add', element: step.element, kind: cur.kind, ...(cur.parent !== null ? { parent: cur.parent } : {}), name: cur.name, attrs: structuredClone(cur.attrs) } : null;
    case 'rename': return { op: 'rename', element: step.element, from: step.to, to: step.from };
    case 'retype': return { op: 'retype', element: step.element, from: step.to, to: step.from };
    case 'change': return { op: 'change', element: step.element, property: step.property, from: step.to, to: step.from };
  }
  return null;
}

/**
 * What a step does to data already stored: additive (nothing to migrate), destructive (data is lost), needs-backfill
 * (existing rows need a value or may violate the new rule), rename, or none.
 * A member added under an element its own revision added holds no rows yet, so it is additive.
 * @param {Schema} s the schema before the step @param {any} step @param {Set<string>} [fresh] uids added earlier in the same revision
 * @returns {string}
 */
export function dataEffect(s, step, fresh = new Set()) {
  const cur = s.get(step.element);
  const kind = step.op === 'add' ? step.kind : cur?.kind;
  const member = typeof kind === 'string' && kind.includes('.');
  switch (step.op) {
    case 'add': {
      if (!member || kind === 'type.values' || kind === 'type.variants' || fresh.has(step.parent)) return 'additive';
      const a = isObj(step.attrs) ? step.attrs : {};
      const optional = a.optional === true || /^option</.test(String(a.type ?? '')) || isObj(a.column) && a.column.default !== undefined;
      return kind === 'record.fields' && !optional ? 'needs-backfill' : 'additive';
    }
    case 'remove': return 'destructive';
    case 'rename': return 'rename';
    case 'retype': {
      const from = String(step.from ?? ''), to = String(step.to ?? '');
      if (WIDENINGS.has(`${from}>${to}`) || to === `option<${from}>`) return 'additive';
      if (from === `option<${to}>`) return 'needs-backfill';
      return 'needs-backfill';
    }
    case 'change': {
      const p = step.property;
      if (p === 'optional') return step.to === true ? 'additive' : 'needs-backfill';
      if (['key', 'unique', 'refersTo', 'refersToFields', 'indexes', 'storage', 'rules'].includes(p)) {
        const was = step.from === undefined || step.from === null || (Array.isArray(step.from) && step.from.length === 0);
        return was ? 'needs-backfill' : step.to === undefined || step.to === null ? 'additive' : 'needs-backfill';
      }
      if (p === 'column') {
        const rest = (/** @type {any} */ c) => canonical(isObj(c) ? { ...c, name: undefined } : c);
        return rest(step.from) === rest(step.to) ? 'rename' : 'needs-backfill';
      }
      if (p === 'codeName' || p === 'wireName') return 'rename';
      return 'none';
    }
  }
  return 'none';
}

/**
 * The steps that turn schema a into schema b: adds parents first, removes children first, then renames, retypes
 * and changes, each list in a stable order.
 * @param {Schema} a @param {Schema} b @returns {any[]}
 */
export function diffSchemas(a, b) {
  /** @param {Schema} s @param {string} u @returns {number} */
  const depth = (s, u) => { let n = 0; let p = s.get(u)?.parent ?? null; while (p !== null && n < 64) { n++; p = s.get(p)?.parent ?? null; } return n; };
  const adds = [...b.keys()].filter((u) => !a.has(u)).sort((x, y) => depth(b, x) - depth(b, y) || 0);
  const removes = [...a.keys()].filter((u) => !b.has(u)).sort((x, y) => depth(a, y) - depth(a, x) || 0);
  /** @type {any[]} */
  const steps = [];
  for (const u of removes) steps.push({ op: 'remove', element: u });
  for (const u of adds) {
    const e = /** @type {SchemaEntry} */ (b.get(u));
    steps.push({ op: 'add', element: u, kind: e.kind, ...(e.parent !== null ? { parent: e.parent } : {}), name: e.name, ...(Object.keys(e.attrs).length ? { attrs: e.attrs } : {}) });
  }
  for (const [u, x] of a) {
    const y = b.get(u);
    if (!y) continue;
    if (x.name !== y.name) steps.push({ op: 'rename', element: u, from: x.name, to: y.name });
    const props = [...new Set([...Object.keys(x.attrs), ...Object.keys(y.attrs)])].sort();
    for (const p of props) {
      if (canonical(x.attrs[p]) === canonical(y.attrs[p])) continue;
      const step = p === 'type' ? { op: 'retype', element: u } : { op: 'change', element: u, property: p };
      steps.push({ ...step, ...(x.attrs[p] !== undefined ? { from: x.attrs[p] } : {}), ...(y.attrs[p] !== undefined ? { to: y.attrs[p] } : {}) });
    }
  }
  return steps;
}

/**
 * Replay the revisions of a model from the empty schema.
 * @param {Model} model
 * @returns {{schema: Schema, problems: {revision: Entity, step: number, reason: string}[], effects: {revision: string, step: number, op: string, element: string, effect: string}[]}}
 */
export function replay(model) {
  /** @type {Schema} */
  let s = new Map();
  /** @type {{revision: Entity, step: number, reason: string}[]} */
  const problems = [];
  /** @type {{revision: string, step: number, op: string, element: string, effect: string}[]} */
  const effects = [];
  for (const r of model.byKind[REVISION_KIND] ?? []) {
    /** @type {Set<string>} */
    const fresh = new Set();
    list(r.data.steps).forEach((step, i) => {
      const res = applyStep(s, step);
      if (!res.ok) { problems.push({ revision: r, step: i, reason: res.reason }); return; }
      effects.push({ revision: r.id, step: i, op: step.op, element: step.element, effect: dataEffect(s, step, fresh) });
      if (step.op === 'add') fresh.add(step.element);
      s = res.schema;
    });
  }
  return { schema: s, problems, effects };
}

/** The differences between two schemas, as text. @param {Schema} a @param {Schema} b */
export function schemaDifferences(a, b) {
  return diffSchemas(a, b).map((st) => `${st.op} ${st.element}${st.name ? ` "${st.name}"` : ''}${st.property ? ` ${st.property}` : ''}`);
}

/**
 * revision.apply (a step that does not apply to the schema before it) and revision.current (the schema the
 * revisions end at is not the model's). Only when the specification records revisions.
 * @param {Model} model @returns {Diagnostic[]}
 */
export function checkRevisions(model) {
  const revs = model.byKind[REVISION_KIND] ?? [];
  if (!revs.length) return [];
  /** @type {Diagnostic[]} */
  const out = [];
  const { schema, problems } = replay(model);
  for (const p of problems) out.push({ code: 'revision.apply', severity: 'error', message: `Step ${p.step + 1} of revision "${p.revision.id}" does not apply: ${p.reason}.`, entityId: p.revision.id, loc: p.revision.loc, path: [...p.revision.path, 'steps', p.step] });
  if (!problems.length) {
    const diff = schemaDifferences(schema, schemaOf(model));
    const last = revs[revs.length - 1];
    if (diff.length) out.push({ code: 'revision.current', severity: 'error', message: `The revisions end at a schema that is not the model's: ${diff.slice(0, 5).join('; ')}${diff.length > 5 ? `; and ${diff.length - 5} more` : ''}. Record the change with exegra revise.`, entityId: last.id, loc: last.loc, path: last.path });
  }
  return out;
}
