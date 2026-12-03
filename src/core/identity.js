// Stable identity of every named element, kept apart from its name (docs/model-and-format.md, "Identity and
// spelling").
//
// An element is an entity or a named member of one: an item with a required name in a list of objects the
// meta-model declares (record fields, struct fields, union variants and their fields, contract inputs, event
// payload fields, machine variables, ...) and an enum value. Its identity is a uid generated from where it was
// born and recorded once: an entity's is derived from its id, a member's from its parent's uid and its own name,
// so an element nobody renamed needs no record. The rename operations (RenameEntity, RenameMember) record the
// uid in an `identity` entity before the name changes; from then on the record, not the name, decides it.
// Deriving a member from its parent's uid means renaming an entity records one uid and its members follow.
//
// A recorded identity whose member no longer exists is an error (identity.unresolved): that is how a rename made
// by hand, which would lose the identity, is caught instead of passing silently.

import { sha256Hex } from './sha256.js';
import { formsOf, spell, wireForm, targetNames, declaredTargets, checkSpellingRules, FORMS } from './spelling.js';
import { tableName, columnName } from './relational-storage.js';
import { variantWireName } from './type-shapes.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/** @typedef {import('./types.js').Diagnostic} Diagnostic */

/**
 * @typedef {Object} Element
 * @property {string} uid
 * @property {string} site        where it is now: the entity id, or "<entity>/<member>"
 * @property {string} entity      the entity it is, or that holds it
 * @property {string} entityKind
 * @property {string|null} member the member path inside the entity ("fields/total", "variants/card/fields/number")
 * @property {string} name        the entity id, or the member's name
 * @property {string|null} prop   the collection the member is in, as written in its member path ("fields", "storage.rowPolicies")
 * @property {string} scope       elements whose spellings must differ share a scope
 * @property {string|null} parent the uid of the element holding it
 * @property {(string|number)[]} path      the JSON path of the declaration or member
 * @property {(string|number)[]} namePath  the JSON path of the name
 * @property {string|null} recorded the identity entity that records its uid
 * @property {string} derived     the uid it would have unrecorded
 * @property {any} data
 */

export const IDENTITY_KIND = 'identity';
/** Kinds that describe other elements and have no identity of their own. */
const META_KINDS = new Set([IDENTITY_KIND, 'handFile', 'revision']);
/** Members that are plain strings: the values of an enum type. */
const STRING_MEMBERS = /** @type {Record<string, string[]>} */ ({ type: ['values'] });

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);

/** A uid from a seed: "u-" and the first 12 hex digits of its SHA-256. @param {string} seed */
export function deriveUid(seed) {
  return 'u-' + sha256Hex(seed).slice(0, 12);
}
/** @param {string} id */
export const entityUid = (id) => deriveUid('e:' + id);
/** @param {string} parentUid @param {string} prop @param {string} name */
export const memberUid = (parentUid, prop, name) => deriveUid(parentUid + ':' + prop + '/' + name);

/**
 * @typedef {{prop: string, at: string[], nested: Collection[], strings: boolean}} Collection
 */

/** @type {WeakMap<object, Map<string, Collection[]>>} */
const collectionMemo = new WeakMap();

/**
 * The member collections of an entity kind, read from the meta-model: lists of objects whose items have a
 * required name, at any depth of object properties, with the collections nested in their items.
 * @param {any} meta @param {string} kind @returns {Collection[]}
 */
export function collectionsOf(meta, kind) {
  let byKind = collectionMemo.get(meta);
  if (!byKind) collectionMemo.set(meta, (byKind = new Map()));
  const hit = byKind.get(kind);
  if (hit) return hit;
  /** @param {Record<string, any>} props @param {string[]} pre @returns {Collection[]} */
  const scan = (props, pre) => {
    /** @type {Collection[]} */
    const out = [];
    for (const [k, p] of Object.entries(props ?? {})) {
      if (!isObj(p)) continue;
      const at = [...pre, k];
      if (p.type === 'list' && isObj(p.items) && p.items.type === 'object' && isObj(p.items.fields) && p.items.fields.name?.required) {
        out.push({ prop: at.join('.'), at, nested: scan(p.items.fields, []), strings: false });
      } else if (p.type === 'object' && isObj(p.fields)) out.push(...scan(p.fields, at));
    }
    return out;
  };
  const props = meta.entities[kind]?.properties ?? {};
  const list = scan(props, []);
  for (const s of STRING_MEMBERS[kind] ?? []) if (props[s]) list.push({ prop: s, at: [s], nested: [], strings: true });
  byKind.set(kind, list);
  return list;
}

/** @param {any} obj @param {string[]} at */
const dig = (obj, at) => at.reduce((o, k) => (isObj(o) ? o[k] : undefined), obj);

/** The scope of an entity: entities of one kind, with types and records sharing the generated code's. @param {string} kind */
const entityScope = (kind) => 'kind:' + (kind === 'type' || kind === 'record' ? 'type|record' : kind);

/** @param {Entity} e */
const recordKey = (e) => `${e.data.element}\u0000${typeof e.data.member === 'string' ? e.data.member : ''}`;

/**
 * @typedef {Object} IdentityTable
 * @property {Element[]} elements
 * @property {Map<string, Element[]>} byUid
 * @property {Map<string, Element>} bySite
 * @property {Map<string, Entity>} records   identity entity by "element\0member"
 * @property {Entity[]} unresolved           identity entities whose element or member is not there
 * @property {Entity[][]} recordedTwice      identity entities naming one element
 */

/** @type {WeakMap<Model, IdentityTable>} */
const tableMemo = new WeakMap();

/**
 * Every element of a model with its uid.
 * @param {Model} model @returns {IdentityTable}
 */
export function identityTable(model) {
  const hit = tableMemo.get(model);
  if (hit) return hit;
  /** @type {Map<string, Entity>} */
  const records = new Map();
  /** @type {Map<string, Entity[]>} */
  const twice = new Map();
  for (const e of model.byKind[IDENTITY_KIND] ?? []) {
    const k = recordKey(e);
    if (records.has(k)) twice.set(k, [...(twice.get(k) ?? [/** @type {Entity} */ (records.get(k))]), e]);
    else records.set(k, e);
  }
  /** @type {Set<string>} */
  const used = new Set();
  /** @param {string} entity @param {string|null} member */
  const recordOf = (entity, member) => {
    const k = `${entity}\u0000${member ?? ''}`;
    const r = records.get(k);
    if (r) used.add(k);
    return r ?? null;
  };
  /** @type {Element[]} */
  const elements = [];
  for (const e of model.entities.values()) {
    if (META_KINDS.has(e.kind)) continue;
    const rec = recordOf(e.id, null);
    const derived = entityUid(e.id);
    /** @type {Element} */
    const el = {
      uid: rec ? rec.id : derived, site: e.id, entity: e.id, entityKind: e.kind, member: null, name: e.id, prop: null,
      scope: entityScope(e.kind), parent: null, path: e.path, namePath: [...e.path, 'id'], recorded: rec ? rec.id : null, derived, data: e.data,
    };
    elements.push(el);
    /** @param {Element} parent @param {any} data @param {Collection[]} cols @param {string} prefix @param {(string|number)[]} base */
    const members = (parent, data, cols, prefix, base) => {
      for (const c of cols) {
        const items = dig(data, c.at);
        if (!Array.isArray(items)) continue;
        items.forEach((item, i) => {
          const name = c.strings ? item : isObj(item) ? item.name : undefined;
          if (typeof name !== 'string' || !name) return;
          const member = `${prefix}${c.prop}/${name}`;
          const r = recordOf(e.id, member);
          const d = memberUid(parent.uid, c.prop, name);
          const path = [...base, ...c.at, i];
          /** @type {Element} */
          const m = {
            uid: r ? r.id : d, site: `${e.id}/${member}`, entity: e.id, entityKind: e.kind, member, name, prop: c.prop,
            scope: `${parent.site}/${c.prop}`, parent: parent.uid, path, namePath: c.strings ? path : [...path, 'name'],
            recorded: r ? r.id : null, derived: d, data: item,
          };
          elements.push(m);
          if (!c.strings && c.nested.length) members(m, item, c.nested, member + '/', path);
        });
      }
    };
    members(el, e.data, collectionsOf(model.meta, e.kind), '', e.path);
  }
  /** @type {Map<string, Element[]>} */
  const byUid = new Map();
  /** @type {Map<string, Element>} */
  const bySite = new Map();
  for (const el of elements) {
    const l = byUid.get(el.uid);
    if (l) l.push(el); else byUid.set(el.uid, [el]);
    if (!bySite.has(el.site)) bySite.set(el.site, el);
  }
  const unresolved = [...records.entries()].filter(([k]) => !used.has(k)).map(([, e]) => e);
  const table = { elements, byUid, bySite, records, unresolved, recordedTwice: [...twice.values()] };
  tableMemo.set(model, table);
  return table;
}

/**
 * The element a text names: a uid or a site.
 * @param {Model} model @param {string} text @returns {Element|undefined}
 */
export function resolveElement(model, text) {
  const t = identityTable(model);
  const byUid = t.byUid.get(text);
  if (byUid && byUid.length === 1) return byUid[0];
  return t.bySite.get(text);
}

/** The contract-level wire form of a contract member. @param {Model} model @param {Entity} c */
const contractWire = (model, c) => wireForm(isObj(c.data.binding) && c.data.binding.case !== undefined ? c.data.binding.case : model.system?.data?.generation?.wireCase);

/**
 * The spelling of every element: each form of its name, and each target that applies to it.
 * @typedef {{uid: string, site: string, name: string, forms: Record<string, string>, targets: Record<string, string>, overridden: string[]}} Spelling
 * @param {Model} model @returns {Map<string, Spelling>} by site
 */
export function spellingTable(model) {
  const { elements } = identityTable(model);
  const declared = declaredTargets(model);
  const sysWire = model.system?.data?.generation?.wireCase;
  /** @type {Map<string, Spelling>} */
  const out = new Map();
  for (const el of elements) {
    /** @type {Record<string, string>} */
    const targets = {};
    const owner = /** @type {Entity} */ (model.entities.get(el.entity));
    if (el.member === null) {
      if (el.entityKind === 'type' || el.entityKind === 'record') targets.code = typeof el.data.codeName === 'string' && el.data.codeName ? el.data.codeName : spell(el.name, 'pascal');
      if (el.entityKind === 'record') targets.table = tableName(model, owner);
    } else if (el.entityKind === 'record' && el.prop === 'fields') {
      targets.column = columnName(model, el.data);
    } else if (el.entityKind === 'type') {
      const wire = wireForm(owner.data.wireCase !== undefined ? owner.data.wireCase : sysWire);
      if (el.prop === 'fields') targets.wire = spell(el.name, wire);
      else if (el.prop === 'variants') targets.wire = variantWireName(el.name, isObj(owner.data.encoding) ? owner.data.encoding.variantCase : undefined);
      else if (el.prop === 'fields' || /\/fields$/.test(el.scope)) targets.wire = spell(el.name, wire);
    } else if (el.entityKind === 'contract' && (el.prop === 'inputs' || el.prop === 'outputs' || el.prop === 'errors')) {
      targets.wire = spell(el.name, contractWire(model, owner));
    } else if (el.entityKind === 'event' && el.prop === 'payload') {
      targets.wire = spell(el.name, wireForm(sysWire));
    }
    for (const [t, form] of Object.entries(declared)) targets[t] = spell(el.name, form);
    const rec = el.recorded ? model.entities.get(el.recorded) : undefined;
    /** @type {string[]} */
    const overridden = [];
    if (rec && isObj(rec.data.spellings)) {
      for (const [t, v] of Object.entries(rec.data.spellings)) if (typeof v === 'string') { targets[t] = v; overridden.push(t); }
    }
    if (targets.code !== undefined && el.member === null && typeof el.data.codeName === 'string') overridden.push('code');
    if (targets.table !== undefined && isObj(el.data.storage) && typeof el.data.storage.table === 'string') overridden.push('table');
    if (targets.column !== undefined && isObj(el.data.column) && typeof el.data.column.name === 'string') overridden.push('column');
    out.set(el.site, { uid: el.uid, site: el.site, name: el.name, forms: formsOf(el.name), targets, overridden: [...new Set(overridden)] });
  }
  return out;
}

/**
 * The identity and spelling rules:
 *   identity.unresolved      a recorded identity names an element or member that is not there (renamed by hand?)
 *   identity.recorded-twice  two identity entities record one element
 *   identity.duplicate       two elements have one uid
 *   identity.spelling-target an override names a target that is neither built in nor declared
 *   spelling.collision       two elements of one scope are spelled alike in a form or a target
 *   generation.spelling      the spelling rules are malformed
 * @param {Model} model @returns {Diagnostic[]}
 */
export function checkIdentity(model) {
  /** @type {Diagnostic[]} */
  const out = [...checkSpellingRules(model)];
  const t = identityTable(model);
  /** @param {string} code @param {Entity} e @param {string} message @param {(string|number)[]} [at] */
  const err = (code, e, message, at = []) => out.push({ code, severity: 'error', message, entityId: e.id, loc: e.loc, path: [...e.path, ...at] });
  for (const r of t.unresolved) {
    const where = typeof r.data.member === 'string' ? `member "${r.data.member}" of "${r.data.element}"` : `"${r.data.element}"`;
    err('identity.unresolved', r, `Identity ${r.id} records ${where}, which does not exist. A rename made by hand loses an identity: rename with RenameMember (or RenameEntity), or delete the identity if the element was removed.`, ['member']);
  }
  for (const group of t.recordedTwice) for (const r of group.slice(1)) err('identity.recorded-twice', r, `Identity ${r.id} records the same element as ${group[0].id}; an element has one identity.`);
  for (const [uid, els] of t.byUid) {
    const sites = [...new Set(els.map((e) => e.site))];
    if (sites.length < 2) continue;
    const e = /** @type {Entity} */ (model.entities.get(els[1].entity));
    out.push({ code: 'identity.duplicate', severity: 'error', message: `Elements ${sites.map((s) => `"${s}"`).join(' and ')} have the same identity ${uid}${els.some((x) => x.recorded) ? ': a name was reused after a rename; record a fresh identity for the new element' : ''}.`, entityId: e.id, loc: e.loc, path: els[1].path });
  }
  const targets = new Set(targetNames(model));
  for (const r of model.byKind[IDENTITY_KIND] ?? []) {
    if (!isObj(r.data.spellings)) continue;
    for (const k of Object.keys(r.data.spellings)) if (!targets.has(k)) err('identity.spelling-target', r, `Identity ${r.id} overrides the spelling for "${k}", which is not a target (${[...targets].join(', ')}).`, ['spellings', k]);
  }
  out.push(...spellingCollisions(model));
  return out;
}

/** Targets whose collisions other rules report: entity.code-name, and record.table-duplicate (which knows namespaces). */
const OWN_RULE_TARGETS = new Set(['code', 'table']);

/**
 * Two elements of one scope with different names spelled alike in a form or a target. Elements with the same name
 * are left to the rules about repeated names.
 * @param {Model} model @returns {Diagnostic[]}
 */
export function spellingCollisions(model) {
  const t = identityTable(model);
  const sp = spellingTable(model);
  /** @type {Map<string, Element[]>} */
  const scopes = new Map();
  for (const el of t.elements) {
    const l = scopes.get(el.scope);
    if (l) l.push(el); else scopes.set(el.scope, [el]);
  }
  /** @type {Diagnostic[]} */
  const out = [];
  for (const els of scopes.values()) {
    if (els.length < 2) continue;
    /** @type {Map<string, Map<string, Element[]>>} spelling -> name -> elements, per form or target */
    const seen = new Map();
    for (const el of els) {
      const s = /** @type {Spelling} */ (sp.get(el.site));
      const all = [...FORMS.map((f) => [f, s.forms[f]]), ...Object.entries(s.targets).filter(([k]) => !OWN_RULE_TARGETS.has(k))];
      for (const [k, v] of all) {
        const key = k + '\u0000' + v;
        let byName = seen.get(key);
        if (!byName) seen.set(key, (byName = new Map()));
        const l = byName.get(el.name);
        if (l) l.push(el); else byName.set(el.name, [el]);
      }
    }
    /** @type {Map<string, {a: Element, b: Element, how: string[]}>} */
    const pairs = new Map();
    for (const [key, byName] of seen) {
      if (byName.size < 2) continue;
      const [how, text] = key.split('\u0000');
      const firsts = [...byName.values()].map((l) => l[0]);
      for (let i = 1; i < firsts.length; i++) {
        const pk = firsts[0].site + '\u0000' + firsts[i].site;
        const p = pairs.get(pk) ?? { a: firsts[0], b: firsts[i], how: [] };
        p.how.push(`${how} "${text}"`);
        pairs.set(pk, p);
      }
    }
    for (const { a, b, how } of pairs.values()) {
      // Variants written alike on the wire are type.union-variants already.
      if (a.prop === 'variants' && sp.get(a.site)?.targets.wire === sp.get(b.site)?.targets.wire) continue;
      const e = /** @type {Entity} */ (model.entities.get(b.entity));
      out.push({ code: 'spelling.collision', severity: 'error', message: `"${a.site}" and "${b.site}" are spelled alike: ${how.join(', ')}. Elements of one scope need names whose spellings differ.`, entityId: e.id, loc: e.loc, path: b.namePath });
    }
  }
  return out;
}

/**
 * Identities, spellings and where each element is: what a generator or importer reads.
 * @param {Model} model
 */
export function identityReport(model) {
  const t = identityTable(model);
  const sp = spellingTable(model);
  return t.elements.map((el) => {
    const s = /** @type {Spelling} */ (sp.get(el.site));
    return { uid: el.uid, site: el.site, kind: el.member === null ? el.entityKind : `${el.entityKind}.${el.prop}`, name: el.name, recorded: el.recorded !== null, forms: s.forms, targets: s.targets };
  });
}

/** The seed an element's derived uid is made from. @param {Element} el */
export function seedOf(el) {
  return el.member === null ? 'e:' + el.entity : `${el.parent}:${el.prop}/${el.name}`;
}
