// The data model: records (owning component, key, fields with personal class,
// references and roles) and copies of them (held by a component, with a scope,
// a freshness bound and an erasure point). The kinds are declared in
// metamodel.json and checked structurally by the parser; this module holds the
// rules that need the whole model:
//
//   consistency (errors)   a record's key and a copy's fields name declared fields,
//                          a numeric bound has a unit
//   data rules (warnings)  the computed rules below, each finding naming the
//                          entity and the field; the six core rules are a claim's
//                          default, the declarative ones (DECLARED_RULES) read markers
//                          a specification adds only where it means them
//
// The same findings drive validation (validate.js), the data-model claim method
// (claims.js), the Data projection and the inspector. Pure and deterministic.

import { componentGraph, ancestorsOf } from './query.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/** @typedef {import('./types.js').Diagnostic} Diagnostic */

/** The literal a field's refersTo uses for a principal id. */
export const PRINCIPAL = 'principal';

export const DATA_RULES = /** @type {const} */ ({
  'erasure-point': { label: 'Erasure point', doc: 'Every copy that holds a personal field or a principal reference states an erasure point (PER-109).' },
  'record-erasure-point': { label: 'Record erasure point', doc: 'Every record with a personal field (or a credential field) states an erasure point or a bounded retention (erasure.point, or erasure.bound with a unit), or has a retention construct that deletes it or anonymises every such field.' },
  'no-principal-in-shared': { label: 'No principal data in a shared copy', doc: 'No shared copy holds a field that refers to the principal or is personal, or depends on authority (D-136).' },
  'party-by-id': { label: 'Party fields by principal id', doc: 'Every field with role party refers to the principal and has a type that is not a name (D-137).' },
  'freshness-bound': { label: 'Freshness bound', doc: 'Every copy states a freshness bound.' },
  'holder-reaches-owner': { label: 'Holder related to owner', doc: "A copy's holder is the owner of each record it copies, contains it or is contained in it, or a directed relationship path leads from one to the other." },
  'principal-not-anonymous-readable': { label: 'No principal data read anonymously', doc: 'No field that is personal data or a principal or data-subject reference is readable, by its read (or the record read), by a role with anonymous holders unless the read states a condition.' },
  'key-covers-dependencies': { label: 'Copy key covers what it reads', doc: 'Every dependency a copy declares in reads is a part of its key, and a shared copy reads nothing marked not shareable.' },
  'erased-form-admissible': { label: 'Erased form admissible', doc: 'Every personal, credential, principal-id or data-subject field used by the key of its record, a unique rule, a constraint, a required field or a guard declares an erasedForm that use admits.' },
  'subject-reference-erasure': { label: 'Data-subject references erased', doc: 'Every record with a field referring to a data-subject record states an erasure point or a bounded retention, has a retention that erases it, or deletes or clears the field with the subject (onDelete cascade or set-null); every copy holding such a field states an erasure point.' },
});
/** @typedef {keyof typeof DATA_RULES} DataRule */
export const RULE_IDS = /** @type {DataRule[]} */ (Object.keys(DATA_RULES));
/** Rules that read markers a specification adds on purpose; a claim lists them, they are not its default. */
export const DECLARED_RULES = /** @type {DataRule[]} */ (['principal-not-anonymous-readable', 'key-covers-dependencies', 'erased-form-admissible', 'subject-reference-erasure']);
/** The rules a data-model claim checks when it lists none. */
export const DEFAULT_RULES = RULE_IDS.filter((r) => !DECLARED_RULES.includes(r));

/**
 * @typedef {Object} Finding
 * @property {DataRule} rule
 * @property {string} entityId      the copy or record the finding is about
 * @property {string[]} fields      the fields concerned, as record.field (empty when the finding is about the copy as a whole)
 * @property {string[]} records     records involved
 * @property {(string|number)[]} sub  path below the entity
 * @property {string} message
 */

/**
 * @typedef {Object} HeldField
 * @property {Entity} record
 * @property {any} field   the field declaration
 * @property {number} index index in the record's fields
 * @property {number|null} at index in the copy's fields list, null when the copy holds every field
 */

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);

/** The well-formed field declarations of a record, with their index. @param {Entity} record */
export function recordFields(record) {
  const list = Array.isArray(record.data.fields) ? record.data.fields : [];
  return list.map((/** @type {any} */ f, /** @type {number} */ index) => ({ field: f, index })).filter(({ field }) => isObj(field) && typeof field.name === 'string');
}

/** The records a copy is of, resolved. @param {Model} model @param {Entity} copy @returns {Entity[]} */
export function sourcesOf(model, copy) {
  const ids = Array.isArray(copy.data.of) ? copy.data.of : [];
  /** @type {Entity[]} */
  const out = [];
  for (const id of ids) {
    const e = typeof id === 'string' ? model.entities.get(id) : undefined;
    if (e && e.kind === 'record' && !out.includes(e)) out.push(e);
  }
  return out;
}

/** Copies whose `of` names the record. @param {Model} model @param {string} recordId @returns {Entity[]} */
export function copiesOf(model, recordId) {
  return (model.byKind.copy ?? []).filter((c) => Array.isArray(c.data.of) && c.data.of.includes(recordId));
}

/**
 * The fields a copy holds, resolved against its source records. A name is a
 * field of exactly one source record, or record-id.field.
 * @param {Model} model @param {Entity} copy
 * @returns {{held: HeldField[], unknown: {name: string, at: number}[], ambiguous: {name: string, at: number, records: string[]}[]}}
 */
export function copyFields(model, copy) {
  const sources = sourcesOf(model, copy);
  /** @type {HeldField[]} */
  const held = [];
  /** @type {{name: string, at: number}[]} */
  const unknown = [];
  /** @type {{name: string, at: number, records: string[]}[]} */
  const ambiguous = [];
  if (!Array.isArray(copy.data.fields)) {
    for (const record of sources) for (const { field, index } of recordFields(record)) held.push({ record, field, index, at: null });
    return { held, unknown, ambiguous };
  }
  copy.data.fields.forEach((/** @type {any} */ name, /** @type {number} */ at) => {
    if (typeof name !== 'string') return;
    const dot = name.indexOf('.');
    /** @type {HeldField[]} */
    let matches = [];
    if (dot > 0) {
      const record = sources.find((r) => r.id === name.slice(0, dot));
      const fname = name.slice(dot + 1);
      if (record) matches = recordFields(record).filter(({ field }) => field.name === fname).map(({ field, index }) => ({ record, field, index, at }));
    } else {
      for (const record of sources) for (const { field, index } of recordFields(record)) if (field.name === name) matches.push({ record, field, index, at });
    }
    if (!matches.length) unknown.push({ name, at });
    else if (matches.length > 1) ambiguous.push({ name, at, records: matches.map((m) => m.record.id) });
    else held.push(matches[0]);
  });
  return { held, unknown, ambiguous };
}

/** A field names or identifies a principal: personal data, or a principal id. @param {any} f */
export const isPrincipalData = (f) => typeof f.personal === 'string' || f.refersTo === PRINCIPAL;

/** The ids of the records declared data subjects. @param {Model} model @returns {Set<string>} */
export const subjectRecords = (model) => new Set((model.byKind.record ?? []).filter((r) => r.data.dataSubject === true).map((r) => r.id));

/** A field that refers to a data-subject record. @param {Set<string>} subjects @param {any} f */
export const isSubjectRef = (subjects, f) => typeof f.refersTo === 'string' && subjects.has(f.refersTo);

/** Principal data, or a reference to a data subject, which counts as personal data. @param {Set<string>} subjects @param {any} f */
export const isPersonalData = (subjects, f) => isPrincipalData(f) || isSubjectRef(subjects, f);

/** The read of a field: its own, else its record's. @param {Entity} record @param {any} f @returns {any} */
const effectiveRead = (record, f) => (isObj(f.read) ? f.read : isObj(record.data.read) ? record.data.read : undefined);

/** A read with a condition that is not blank. @param {any} read */
const readConditioned = (read) => typeof read.condition === 'string' && read.condition.trim() !== '';

/** The usage names of a field the erased-form rule checks, with the erased forms each admits. */
const ERASED_USES = /** @type {const} */ ({
  key: { admits: ['seal'], why: 'a key must stay present and distinct' },
  unique: { admits: ['seal', 'null'], why: 'erased values must stay distinct from each other and from live ones' },
  required: { admits: ['seal', 'tombstone'], why: 'a required field cannot become empty' },
  constraint: { admits: ['seal', 'null'], why: 'a tombstone value need not meet the constraint' },
  guard: { admits: ['null', 'tombstone'], why: 'a guard cannot read a value sealed under a shredded key' },
});

/**
 * Where a record uses a field in a way its erased form must survive.
 * @param {Entity} record @param {any} f @returns {(keyof typeof ERASED_USES)[]}
 */
function erasedUses(record, f) {
  /** @type {(keyof typeof ERASED_USES)[]} */
  const uses = [];
  const d = record.data;
  if (Array.isArray(d.key) && d.key.includes(f.name)) uses.push('key');
  if (Array.isArray(d.unique) && d.unique.some((/** @type {any} */ u) => Array.isArray(u) && u.includes(f.name))) uses.push('unique');
  if (f.optional !== true) uses.push('required');
  if (isObj(f.constraints) && Object.keys(f.constraints).length) uses.push('constraint');
  if (Array.isArray(d.guards) && d.guards.some((/** @type {any} */ g) => isObj(g) && Array.isArray(g.fields) && g.fields.includes(f.name))) uses.push('guard');
  return uses;
}

/**
 * A field whose record must state how it is erased: personal data (a personal
 * class), or a credential. A credential is treated like personal data for this
 * rule only, because keeping one past the end of its owner is the worse error.
 * @param {any} f
 */
export const isErasableRecordField = (f) => typeof f.personal === 'string' || f.classification === 'personal' || f.classification === 'credential';

/** A record states an erasure point or a bounded retention. @param {any} erasure */
export const erasureStated = (erasure) => isObj(erasure) && (
  (typeof erasure.point === 'string' && erasure.point.trim() !== '') ||
  (typeof erasure.bound === 'number' && Number.isFinite(erasure.bound) && typeof erasure.unit === 'string')
);

/**
 * A retention construct of the record (section retentions) that removes its erasable fields when it ends:
 * delete, or anonymise naming every one of them. Its keepFor or until is the erasure point.
 * @param {Model} model @param {Entity} record @param {string[]} names
 */
const retentionErases = (model, record, names) => (model.byKind.retention ?? []).some((t) => t.data.record === record.id && t.data.keepFor !== 'permanent' && (
  t.data.then === 'delete' || (t.data.then === 'anonymise' && Array.isArray(t.data.fields) && names.every((n) => t.data.fields.includes(n)))));

/** A type that is a name rather than an id: its text contains the word name or handle. @param {any} type */
export const isNameType = (type) => typeof type === 'string' && /(^|[^a-z])(name|handle)s?($|[^a-z])/i.test(type);

/** @param {HeldField} h */
const qualified = (h) => `${h.record.id}.${h.field.name}`;

/** @param {any} bound */
const hasBound = (bound) => (typeof bound === 'number' && Number.isFinite(bound)) || (typeof bound === 'string' && bound.trim() !== '');

/**
 * Consistency checks of records and copies (errors).
 * @param {Model} model @returns {Diagnostic[]}
 */
export function checkDataConsistency(model) {
  /** @type {Diagnostic[]} */
  const out = [];
  /** @param {string} code @param {Entity} e @param {string} message @param {(string|number)[]} sub */
  const err = (code, e, message, sub) => out.push({ code, severity: 'error', message, entityId: e.id, loc: e.loc, path: [...e.path, ...sub] });
  for (const r of model.byKind.record ?? []) {
    const seen = new Set();
    for (const { field, index } of recordFields(r)) {
      if (seen.has(field.name)) err('record.field-duplicate', r, `Record "${r.id}" declares field "${field.name}" twice.`, ['fields', index, 'name']);
      seen.add(field.name);
    }
    (Array.isArray(r.data.key) ? r.data.key : []).forEach((/** @type {any} */ k, /** @type {number} */ i) => {
      if (typeof k === 'string' && !seen.has(k)) err('record.key-field', r, `Key "${k}" of record "${r.id}" is not one of its fields.`, ['key', i]);
    });
    // One way to say personal: the personal class. A classification of personal must
    // go with a class, and a field with a class may only be classified personal.
    for (const { field, index } of recordFields(r)) {
      if (field.classification === 'personal' && typeof field.personal !== 'string') err('field.classification-personal', r, `Field "${field.name}" of record "${r.id}" is classified personal but names no personal-data class; give its class in "personal".`, ['fields', index, 'classification']);
      if (typeof field.personal === 'string' && field.classification !== undefined && field.classification !== 'personal') err('field.classification-conflict', r, `Field "${field.name}" of record "${r.id}" has personal class "${field.personal}" and classification "${field.classification}"; a personal field is classified personal or not at all.`, ['fields', index, 'classification']);
    }
    (Array.isArray(r.data.guards) ? r.data.guards : []).forEach((/** @type {any} */ g, /** @type {number} */ gi) => {
      if (!isObj(g) || !Array.isArray(g.fields)) return;
      g.fields.forEach((/** @type {any} */ n, /** @type {number} */ i) => {
        if (typeof n === 'string' && !seen.has(n)) err('record.guard-field', r, `Guard ${typeof g.name === 'string' ? `"${g.name}" ` : ''}of record "${r.id}" reads "${n}", which is not one of its fields.`, ['guards', gi, 'fields', i]);
      });
    });
    const erasure = r.data.erasure;
    if (isObj(erasure) && typeof erasure.bound === 'number' && erasure.unit === undefined) err('record.bound-unit', r, `The erasure bound of record "${r.id}" is a number and needs a "unit".`, ['erasure', 'bound']);
  }
  for (const c of model.byKind.copy ?? []) {
    const of = Array.isArray(c.data.of) ? c.data.of : [];
    if (!of.length) err('copy.of-empty', c, `Copy "${c.id}" must name at least one record in "of".`, ['of']);
    const { unknown, ambiguous } = copyFields(model, c);
    for (const u of unknown) err('copy.field-unknown', c, `Copy "${c.id}" holds "${u.name}", which is not a field of ${of.length === 1 ? `record "${of[0]}"` : `any of ${of.map((/** @type {any} */ x) => `"${x}"`).join(', ')}`}.`, ['fields', u.at]);
    for (const a of ambiguous) err('copy.field-ambiguous', c, `Field "${a.name}" of copy "${c.id}" is declared by ${a.records.join(' and ')}; write record-id.${a.name}.`, ['fields', a.at]);
    for (const part of ['freshness', 'erasure']) {
      const v = c.data[part];
      if (!isObj(v)) continue;
      if (typeof v.bound === 'number' && v.unit === undefined) err('copy.bound-unit', c, `The ${part} bound of copy "${c.id}" is a number and needs a "unit".`, [part, 'bound']);
      if (part === 'freshness' && v.bound !== undefined && typeof v.bound !== 'number' && typeof v.bound !== 'string') err('copy.freshness-bound', c, `The freshness bound of copy "${c.id}" must be a number or a text.`, [part, 'bound']);
    }
  }
  return out;
}

/**
 * Compute the data rules.
 * @param {Model} model
 * @returns {{findings: Finding[], checked: Record<DataRule, number>}}
 *   `checked` counts, per rule, what the rule looked at: copies with principal data,
 *   shared copies, party fields, copies, and (copy, record) pairs.
 */
export function dataFindings(model) {
  /** @type {Finding[]} */
  const findings = [];
  /** @type {Record<DataRule, number>} */
  const checked = /** @type {Record<DataRule, number>} */ (Object.fromEntries(RULE_IDS.map((r) => [r, 0])));
  const copies = model.byKind.copy ?? [];
  if (!copies.length && !(model.byKind.record ?? []).length) return { findings, checked };
  const graph = componentGraph(model);
  const subjects = subjectRecords(model);

  for (const c of copies) {
    const { held } = copyFields(model, c);
    const records = sourcesOf(model, c).map((r) => r.id);
    const principalData = held.filter((h) => isPrincipalData(h.field));
    const personalData = held.filter((h) => isPersonalData(subjects, h.field));
    const subjectRefs = held.filter((h) => isSubjectRef(subjects, h.field));
    /** @param {HeldField[]} hs */
    const fieldSub = (hs) => (hs[0] && hs[0].at !== null ? ['fields', hs[0].at] : ['of']);

    // 1. Erasure point.
    if (principalData.length) {
      checked['erasure-point']++;
      const point = isObj(c.data.erasure) ? c.data.erasure.point : undefined;
      if (!(typeof point === 'string' && point.trim())) {
        findings.push({
          rule: 'erasure-point', entityId: c.id, fields: principalData.map(qualified), records, sub: ['erasure'],
          message: `Copy "${c.id}" holds ${describe(principalData)} but states no erasure point, so a deletion cannot be shown to reach it.`,
        });
      }
    }

    // 2. No principal data in a shared copy (D-136).
    if (c.data.scope === 'shared') {
      checked['no-principal-in-shared']++;
      if (personalData.length) {
        findings.push({
          rule: 'no-principal-in-shared', entityId: c.id, fields: personalData.map(qualified), records, sub: fieldSub(personalData),
          message: `Shared copy "${c.id}" holds ${describe(personalData)}; a copy served to more than one viewer must not name a principal or a data subject.`,
        });
      }
      if (c.data.dependsOnAuthority === true) {
        findings.push({
          rule: 'no-principal-in-shared', entityId: c.id, fields: [], records, sub: ['dependsOnAuthority'],
          message: `Shared copy "${c.id}" depends on authority; a copy served to more than one viewer cannot depend on who is asking.`,
        });
      }
    }

    // Data-subject references reach the copy: it states an erasure point.
    if (subjectRefs.length) {
      checked['subject-reference-erasure']++;
      const point = isObj(c.data.erasure) ? c.data.erasure.point : undefined;
      if (!(typeof point === 'string' && point.trim())) {
        findings.push({
          rule: 'subject-reference-erasure', entityId: c.id, fields: subjectRefs.map(qualified), records, sub: ['erasure'],
          message: `Copy "${c.id}" holds ${describe(subjectRefs)} but states no erasure point, so erasing the data subject cannot be shown to reach it.`,
        });
      }
    }

    // The key covers every dependency the copy declares; a shared copy reads nothing that is not shareable.
    if (Array.isArray(c.data.reads)) {
      checked['key-covers-dependencies']++;
      const parts = (Array.isArray(c.data.key) ? c.data.key : []).filter(isObj).map((/** @type {any} */ k) => `${k.kind}:${k.ref ?? ''}`);
      c.data.reads.forEach((/** @type {any} */ d, /** @type {number} */ i) => {
        if (!isObj(d) || typeof d.kind !== 'string') return;
        const name = `${d.kind}${typeof d.ref === 'string' ? ` "${d.ref}"` : ''}`;
        if (!parts.includes(`${d.kind}:${d.ref ?? ''}`)) {
          findings.push({ rule: 'key-covers-dependencies', entityId: c.id, fields: [], records, sub: ['reads', i], message: `Copy "${c.id}" reads ${name}, which is not a part of its key, so two answers that differ in it share one entry.` });
        }
        if (c.data.scope === 'shared' && d.shareable === false) {
          findings.push({ rule: 'key-covers-dependencies', entityId: c.id, fields: [], records, sub: ['reads', i, 'shareable'], message: `Shared copy "${c.id}" reads ${name}, which is not shareable.` });
        }
      });
    }

    // 4. Freshness bound.
    checked['freshness-bound']++;
    if (!(isObj(c.data.freshness) && hasBound(c.data.freshness.bound))) {
      findings.push({ rule: 'freshness-bound', entityId: c.id, fields: [], records, sub: ['freshness'], message: `Copy "${c.id}" states no freshness bound.` });
    }

    // 5. The holder is related to each record's owner.
    const holder = typeof c.data.heldBy === 'string' ? model.entities.get(c.data.heldBy) : undefined;
    if (holder && holder.kind === 'component') {
      for (const r of sourcesOf(model, c)) {
        const owner = typeof r.data.owner === 'string' ? model.entities.get(r.data.owner) : undefined;
        if (!owner || owner.kind !== 'component') continue;
        checked['holder-reaches-owner']++;
        if (related(model, graph, holder.id, owner.id)) continue;
        findings.push({
          rule: 'holder-reaches-owner', entityId: c.id, fields: [], records: [r.id], sub: ['heldBy'],
          message: `Copy "${c.id}" is held by "${holder.id}", but no relationship path leads between it and "${owner.id}", the owner of record "${r.id}", in either direction.`,
        });
      }
    }
  }

  // 6. Record erasure point: a record with a personal (or credential) field states how it is erased.
  for (const r of model.byKind.record ?? []) {
    const erasable = recordFields(r).filter(({ field }) => isErasableRecordField(field));
    if (!erasable.length) continue;
    checked['record-erasure-point']++;
    if (erasureStated(r.data.erasure) || retentionErases(model, r, erasable.map(({ field }) => field.name))) continue;
    const fields = erasable.map(({ field }) => `${r.id}.${field.name}`);
    findings.push({
      rule: 'record-erasure-point', entityId: r.id, fields, records: [r.id], sub: ['erasure'],
      message: `Record "${r.id}" holds ${describeRecord(erasable.map(({ field }) => field))} but states neither an erasure point nor a bounded retention, so a deletion cannot be shown to remove it.`,
    });
  }

  for (const r of model.byKind.record ?? []) {
    const fields = recordFields(r);
    // Principal data read anonymously.
    for (const { field, index } of fields) {
      if (!isPersonalData(subjects, field)) continue;
      const read = effectiveRead(r, field);
      if (!read) continue;
      checked['principal-not-anonymous-readable']++;
      if (readConditioned(read)) continue;
      const anonymous = (Array.isArray(read.roles) ? read.roles : []).filter((/** @type {any} */ id) => {
        const role = typeof id === 'string' ? model.entities.get(id) : undefined;
        return role?.kind === 'role' && Array.isArray(role.data.holders) && role.data.holders.includes('anonymous');
      });
      if (!anonymous.length) continue;
      const holds = isPrincipalData(field) ? (typeof field.personal === 'string' ? `personal data (${field.personal})` : 'a principal id') : `a reference to data subject "${field.refersTo}"`;
      findings.push({
        rule: 'principal-not-anonymous-readable', entityId: r.id, fields: [`${r.id}.${field.name}`], records: [r.id], sub: isObj(field.read) ? ['fields', index, 'read'] : ['read'],
        message: `Field "${field.name}" of record "${r.id}" holds ${holds} and is readable by ${anonymous.map((/** @type {string} */ a) => `"${a}"`).join(', ')}, which anonymous callers hold, with no condition.`,
      });
    }
    // Erased forms the record's uses admit, once the record states an erased form or guards.
    const erasedForms = Array.isArray(r.data.guards) || fields.some(({ field }) => field.erasedForm !== undefined);
    for (const { field, index } of fields) {
      if (!erasedForms || !(isErasableRecordField(field) || isPersonalData(subjects, field))) continue;
      const uses = erasedUses(r, field);
      if (!uses.length) continue;
      checked['erased-form-admissible']++;
      const form = field.erasedForm;
      const refused = uses.filter((u) => !(/** @type {readonly string[]} */ (ERASED_USES[u].admits)).includes(form));
      if (!refused.length) continue;
      findings.push({
        rule: 'erased-form-admissible', entityId: r.id, fields: [`${r.id}.${field.name}`], records: [r.id], sub: ['fields', index, ...(form === undefined ? [] : ['erasedForm'])],
        message: form === undefined
          ? `Personal field "${field.name}" of record "${r.id}" is used as ${uses.join(', ')} but declares no erasedForm, so its erasure may be refused.`
          : `Personal field "${field.name}" of record "${r.id}" is erased as ${form}, which its use as ${refused.map((u) => `${u} (${ERASED_USES[u].why})`).join(' and ')} does not admit.`,
      });
    }
    // References to a data subject are erased with it.
    const refs = fields.filter(({ field }) => isSubjectRef(subjects, field));
    if (refs.length) {
      checked['subject-reference-erasure']++;
      const open = refs.filter(({ field }) => field.onDelete !== 'cascade' && field.onDelete !== 'set-null');
      if (open.length && !erasureStated(r.data.erasure) && !retentionErases(model, r, open.map(({ field }) => field.name))) {
        const targets = [...new Set(open.map(({ field }) => String(field.refersTo)))];
        findings.push({
          rule: 'subject-reference-erasure', entityId: r.id, fields: open.map(({ field }) => `${r.id}.${field.name}`), records: [r.id, ...targets], sub: ['fields', open[0].index],
          message: `Record "${r.id}" refers to data subject ${targets.map((t) => `"${t}"`).join(', ')} through ${open.map(({ field }) => `"${field.name}"`).join(', ')}, but neither deletes nor clears ${open.length === 1 ? 'it' : 'them'} with the subject (onDelete cascade or set-null) nor states an erasure point, a bounded retention or a retention that erases ${open.length === 1 ? 'it' : 'them'}.`,
        });
      }
    }
  }

  // 3. Party fields by principal id (D-137).
  for (const r of model.byKind.record ?? []) {
    for (const { field, index } of recordFields(r)) {
      if (field.role !== 'party') continue;
      checked['party-by-id']++;
      const problems = [];
      if (field.refersTo !== PRINCIPAL) problems.push(field.refersTo === undefined ? 'does not refer to the principal' : `refers to "${field.refersTo}", not the principal`);
      if (isNameType(field.type)) problems.push(`has the name type "${field.type}"`);
      if (problems.length) {
        findings.push({
          rule: 'party-by-id', entityId: r.id, fields: [`${r.id}.${field.name}`], records: [r.id], sub: ['fields', index],
          message: `Party field "${field.name}" of record "${r.id}" ${problems.join(' and ')}; a party is held by principal id, never by name.`,
        });
      }
    }
  }
  return { findings, checked };
}

/** @param {any[]} fs */
function describeRecord(fs) {
  const parts = fs.map((f) => `"${f.name}" (${typeof f.personal === 'string' ? `personal: ${f.personal}` : f.classification})`);
  return `${parts.length === 1 ? 'field' : 'fields'} ${parts.join(', ')}`;
}

/** @param {HeldField[]} hs */
function describe(hs) {
  const parts = hs.map((h) => `${qualified(h)} (${typeof h.field.personal === 'string' ? `personal: ${h.field.personal}` : h.field.refersTo === PRINCIPAL ? 'principal id' : `data subject: ${h.field.refersTo}`})`);
  return `${parts.length === 1 ? 'field' : 'fields'} ${parts.join(', ')}`;
}

/**
 * Same component, containment either way, or a directed path either way.
 * @param {Model} model @param {Map<string, {to: string}[]>} graph @param {string} a @param {string} b
 */
function related(model, graph, a, b) {
  if (a === b) return true;
  if (ancestorsOf(model, a).includes(b) || ancestorsOf(model, b).includes(a)) return true;
  return reaches(graph, a, b) || reaches(graph, b, a);
}

/** @param {Map<string, {to: string}[]>} graph @param {string} from @param {string} to */
function reaches(graph, from, to) {
  const seen = new Set([from]);
  const queue = [from];
  for (let i = 0; i < queue.length; i++) {
    for (const e of graph.get(queue[i]) ?? []) {
      if (e.to === to) return true;
      if (!seen.has(e.to)) { seen.add(e.to); queue.push(e.to); }
    }
  }
  return false;
}

/**
 * The data rules as validation warnings, code data.<rule>.
 * @param {Model} model @returns {Diagnostic[]}
 */
export function dataRuleDiagnostics(model) {
  return dataFindings(model).findings.map((f) => {
    const e = /** @type {Entity} */ (model.entities.get(f.entityId));
    return { code: `data.${f.rule}`, severity: /** @type {const} */ ('warning'), message: f.message, entityId: e.id, loc: e.loc, path: [...e.path, ...f.sub] };
  });
}

/**
 * Evaluate a data-model claim: `rules` (default: the six core rules), optionally narrowed
 * to the copies and fields of `records`.
 * @param {Model} model @param {any} ev
 * @returns {{outcome: 'pass'|'fail'|'undecided', scope: string, explanation: string, selected: string[], counterexample?: {summary: string, entities: string[]}}}
 */
export function evaluateDataClaim(model, ev) {
  const rules = Array.isArray(ev.rules) ? ev.rules : DEFAULT_RULES;
  const unknown = rules.filter((/** @type {any} */ r) => !RULE_IDS.includes(r));
  if (unknown.length) return { outcome: 'undecided', scope: 'Nothing was checked.', explanation: `Unknown data rule${unknown.length === 1 ? '' : 's'} ${unknown.map((/** @type {any} */ r) => `"${r}"`).join(', ')}; the rules are ${RULE_IDS.join(', ')}.`, selected: [] };
  if (!rules.length) return { outcome: 'undecided', scope: 'Nothing was checked.', explanation: 'The claim lists no data rule.', selected: [] };
  const only = Array.isArray(ev.records) ? new Set(ev.records) : typeof ev.records === 'string' ? new Set([ev.records]) : null;
  const scoped = only ? narrow(model, only) : model;
  const { findings, checked } = dataFindings(scoped);
  const mine = findings.filter((f) => rules.includes(f.rule));
  const selected = [...new Set([...(scoped.byKind.record ?? []), ...(scoped.byKind.copy ?? [])].map((e) => e.id))];
  const counts = rules.map((/** @type {DataRule} */ r) => `${r} ${checked[r]}`).join(', ');
  const scope = `Checked the ${(scoped.byKind.record ?? []).length} records and ${(scoped.byKind.copy ?? []).length} copies${only ? ` of ${[...only].join(', ')}` : ''} at this model revision against ${rules.length === 1 ? 'rule' : 'rules'} ${rules.join(', ')} (items checked per rule: ${counts}).${declaredMarkersLimit(rules)}`;
  if (mine.length) {
    const first = mine[0];
    return {
      outcome: 'fail', scope, selected,
      explanation: `${first.message}${mine.length > 1 ? ` ${mine.length - 1} more ${mine.length === 2 ? 'finding' : 'findings'}: ${mine.slice(1).map((f) => `${f.rule} on ${f.entityId}`).join(', ')}.` : ''}`,
      counterexample: { summary: mine.map((f) => `${f.rule}: ${f.entityId}${f.fields.length ? ` (${f.fields.join(', ')})` : ''}`).join('; '), entities: [...new Set(mine.flatMap((f) => [f.entityId, ...f.records]))] },
    };
  }
  const vacuous = rules.filter((/** @type {DataRule} */ r) => checked[r] === 0);
  if (vacuous.length) return { outcome: 'undecided', scope, selected, explanation: `Rule${vacuous.length === 1 ? '' : 's'} ${vacuous.join(', ')} had nothing to check in this model, so ${vacuous.length === 1 ? 'it holds' : 'they hold'} only vacuously. It is not reported as verified; list only the rules that apply.` };
  return { outcome: 'pass', scope, selected, explanation: `No finding: ${rules.map((/** @type {DataRule} */ r) => DATA_RULES[r].doc).join(' ')}` };
}

/**
 * A view of the model holding only the given records and the copies of them
 * (a copy keeps only the listed sources).
 * @param {Model} model @param {Set<string>} only @returns {Model}
 */
function narrow(model, only) {
  const records = (model.byKind.record ?? []).filter((r) => only.has(r.id));
  const copies = (model.byKind.copy ?? []).filter((c) => Array.isArray(c.data.of) && c.data.of.some((/** @type {any} */ id) => only.has(id)));
  return { ...model, byKind: { ...model.byKind, record: records, copy: copies } };
}

/**
 * The scope sentence for the rules that read only what the model declares about a field: a field counts as
 * personal data only when it declares `personal` or refers to the principal. A field that holds personal data
 * (an email address, say) without declaring it is invisible to these rules.
 * @param {DataRule[]} rules
 */
function declaredMarkersLimit(rules) {
  const reads = rules.filter((r) => r === 'erasure-point' || r === 'no-principal-in-shared');
  if (!reads.length) return '';
  return ` Rule${reads.length === 1 ? '' : 's'} ${reads.join(' and ')} read only the personal markers the model declares (a field's "personal" value or a reference to the principal): a field that holds personal data but declares neither is not seen, so the absence of a finding shows that the declared markers are absent from the copy, not that it holds no personal data.`;
}
