// Relational storage: how records map to tables of a relational store (EX-35). system.generation names the
// conventions once (storageNaming, storageTypes, partitions, rowPolicyKinds); a record states only where it
// deviates (storage, fields[].column, index and check names). The consistency rules are errors, always on; the
// readiness rules apply only when system.generation sets target typescript and storage postgres.
// docs/model-and-format.md#relational-storage. Pure and deterministic.

import { isBuiltinType } from './builtin-types.js';
import { parseTypeName, typeClass } from './codegen-model.js';
import { recordFields } from './data-model.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/** @typedef {import('./types.js').Diagnostic} Diagnostic */
/** @typedef {{code: string, severity: 'error' | 'info', message: string, entityId: string}} Gap */

/** The naming conventions when system.generation.storageNaming leaves one out. */
export const DEFAULT_STORAGE_NAMING = Object.freeze({
  table: 'snake', column: 'snake',
  foreignKey: 'fk_{table}_{column}', unique: '{table}_{columns}_key', index: '{table}_{columns}_idx',
  check: '{table}_{column}_check', rowPolicy: 'pol_{table}_{policy}',
});

/** The placeholders each name template may use. */
const TEMPLATE_PLACEHOLDERS = Object.freeze({ foreignKey: ['table', 'column'], unique: ['table', 'columns'], index: ['table', 'columns'], check: ['table', 'column'], rowPolicy: ['table', 'policy'] });

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v @returns {any[]} */
const list = (v) => (Array.isArray(v) ? v : []);
/** @param {any} v */
const nonEmpty = (v) => typeof v === 'string' && v.trim() !== '';

/** @param {Model} model @returns {any} */
const generation = (model) => (isObj(model.system.data.generation) ? model.system.data.generation : {});

/** True when the specification generates TypeScript over Postgres. @param {Model} model */
export function isTypescriptPostgres(model) {
  const g = generation(model);
  return g.target === 'typescript' && g.storage === 'postgres';
}

/** The naming conventions in force, defaults filled in. @param {Model} model @returns {Record<string, string>} */
export function storageNaming(model) {
  const n = isObj(generation(model).storageNaming) ? generation(model).storageNaming : {};
  /** @type {Record<string, string>} */
  const out = { ...DEFAULT_STORAGE_NAMING };
  for (const k of Object.keys(out)) if (typeof n[k] === 'string') out[k] = n[k];
  return out;
}

/** @param {string} name @param {string} mode */
const conventional = (name, mode) => (mode === 'as-written' ? name : name.replace(/-/g, '_'));

/** Fill a name template. @param {string} template @param {Record<string, string>} values */
export function fillTemplate(template, values) {
  return template.replace(/\{([a-z]+)\}/g, (m, k) => (Object.hasOwn(values, k) ? values[k] : m));
}

/** The table name of a record. @param {Model} model @param {Entity} record @returns {string} */
export function tableName(model, record) {
  const s = isObj(record.data.storage) ? record.data.storage : {};
  return nonEmpty(s.table) ? s.table : conventional(record.id, storageNaming(model).table);
}

/** The column name of a record field. @param {Model} model @param {any} field @returns {string} */
export function columnName(model, field) {
  return isObj(field.column) && nonEmpty(field.column.name) ? field.column.name : conventional(String(field.name), storageNaming(model).column);
}

/**
 * The column type of a type text from system.generation.storageTypes: a declared type id wins over its
 * representation; option<T> and shared<T> are T; an enum is string; a struct, union, list, set or map is json.
 * Undefined when nothing maps it.
 * @param {Model} model @param {any} type @param {Set<string>} [seen] @returns {string|undefined}
 */
export function storageTypeOf(model, type, seen = new Set()) {
  if (typeof type !== 'string') return undefined;
  const types = isObj(generation(model).storageTypes) ? generation(model).storageTypes : {};
  /** @param {string} k */
  const mapped = (k) => (Object.hasOwn(types, k) && nonEmpty(types[k]) ? types[k] : undefined);
  const p = parseTypeName(type);
  if (p.k === 'option' || p.k === 'shared') return storageTypeOf(model, p.of, seen);
  if (p.k !== 'name') return mapped('json');
  const name = p.name;
  if (mapped(name) !== undefined) return mapped(name);
  if (isBuiltinType(name) || seen.has(name)) return undefined;
  seen.add(name);
  const t = model.entities.get(name);
  if (t?.kind !== 'type') return undefined;
  if (t.data.kind === 'enum') return mapped('string');
  if (t.data.kind === 'struct' || t.data.kind === 'union') return mapped('json');
  return storageTypeOf(model, t.data.repr, seen);
}

/** The column type of a record field: its column.type, or its type through storageTypes. @param {Model} model @param {any} field */
export function columnType(model, field) {
  return isObj(field.column) && nonEmpty(field.column.type) ? field.column.type : storageTypeOf(model, field.type);
}

/** True when a field's type is an enum (through option and shared). @param {Model} model @param {any} type */
function isEnumType(model, type) {
  if (typeof type !== 'string') return false;
  const p = parseTypeName(type);
  if (p.k === 'option' || p.k === 'shared') return isEnumType(model, p.of);
  return p.k === 'name' && model.entities.get(p.name)?.kind === 'type' && model.entities.get(p.name)?.data.kind === 'enum';
}

/**
 * The consistency rules of relational storage.
 * @param {Model} model @returns {Diagnostic[]}
 */
export function checkRelationalStorage(model) {
  /** @type {Diagnostic[]} */
  const out = [];
  /** @param {string} code @param {Entity} e @param {string} message @param {(string|number)[]} [sub] @param {'error'|'warning'} [severity] */
  const err = (code, e, message, sub = [], severity = 'error') => out.push({ code, severity, message, entityId: e.id, loc: e.loc, path: [...e.path, ...sub] });
  const sys = model.system;
  const g = generation(model);

  // Conventions, stated once on system.generation.
  if (isObj(g.storageNaming)) {
    for (const [k, allowed] of Object.entries(TEMPLATE_PLACEHOLDERS)) {
      const v = g.storageNaming[k];
      if (v === undefined) continue;
      const used = typeof v === 'string' ? [...v.matchAll(/\{([^}]*)\}/g)].map((m) => m[1]) : [];
      const unknown = used.filter((u) => !allowed.includes(u));
      if (!nonEmpty(v) || unknown.length) err('generation.storage-naming', sys, `system.generation.storageNaming.${k} is ${JSON.stringify(v)}; a ${k} name template uses only ${allowed.map((a) => `{${a}}`).join(' and ')}.`, ['generation', 'storageNaming', k]);
    }
  }
  if (isObj(g.storageTypes)) {
    for (const [k, v] of Object.entries(g.storageTypes)) {
      if (!isBuiltinType(k) && model.entities.get(k)?.kind !== 'type') err('generation.storage-types', sys, `system.generation.storageTypes maps "${k}", which is neither a built-in representation nor a declared type.`, ['generation', 'storageTypes', k]);
      else if (!nonEmpty(v)) err('generation.storage-types', sys, `system.generation.storageTypes maps "${k}" to ${JSON.stringify(v)}; a column type is a non-empty text such as "text".`, ['generation', 'storageTypes', k]);
    }
  }
  /** @type {Map<string, any>} */
  const partitions = new Map();
  list(g.partitions).forEach((p, i) => {
    if (!isObj(p) || typeof p.name !== 'string') return;
    if (partitions.has(p.name)) err('generation.partitions', sys, `system.generation.partitions declares "${p.name}" twice.`, ['generation', 'partitions', i]);
    partitions.set(p.name, p);
  });
  /** @type {Map<string, any>} */
  const policyKinds = new Map();
  list(g.rowPolicyKinds).forEach((k, i) => {
    if (!isObj(k) || typeof k.name !== 'string') return;
    if (policyKinds.has(k.name)) err('generation.row-policy-kinds', sys, `system.generation.rowPolicyKinds declares "${k.name}" twice.`, ['generation', 'rowPolicyKinds', i]);
    policyKinds.set(k.name, k);
  });

  /** @type {Map<string, Entity>} */
  const tables = new Map();
  for (const r of model.byKind.record ?? []) {
    const fields = recordFields(r);
    const byName = new Map(fields.map(({ field }) => [field.name, field]));
    const s = r.data.storage;

    for (const { field, index } of fields) {
      // A composite reference: the leading fields have the names of fields of the referred record.
      if (field.referenceScope !== undefined) {
        const target = typeof field.refersTo === 'string' ? model.entities.get(field.refersTo) : undefined;
        const targetNames = new Set(target?.kind === 'record' ? recordFields(target).map(({ field: f }) => f.name) : []);
        const scope = list(field.referenceScope);
        if (field.refersTo === undefined || target?.kind !== 'record') err('record.reference-scope', r, `Field "${field.name}" of record "${r.id}" states a referenceScope but refers to no record ("refersTo").`, ['fields', index, 'referenceScope']);
        else if (!scope.length) err('record.reference-scope', r, `The referenceScope of field "${field.name}" of record "${r.id}" lists no field.`, ['fields', index, 'referenceScope']);
        else scope.forEach((n, j) => {
          if (typeof n !== 'string' || !byName.has(n) || n === field.name) err('record.reference-scope', r, `The referenceScope of field "${field.name}" of record "${r.id}" names ${JSON.stringify(n)}, which is not another of its fields.`, ['fields', index, 'referenceScope', j]);
          else if (!targetNames.has(n)) err('record.reference-scope', r, `The referenceScope of field "${field.name}" of record "${r.id}" names "${n}", which record "${target.id}" has no field of.`, ['fields', index, 'referenceScope', j]);
        });
      }
      const k = field.constraints;
      if (isObj(k)) {
        const at = ['fields', index, 'constraints'];
        const cls = typeClass(model, field.type);
        const len = (/** @type {any} */ v) => v === undefined || (Number.isInteger(v) && v >= 0);
        if (!len(k.minLength) || !len(k.maxLength)) err('record.field-constraints', r, `The minLength and maxLength of field "${field.name}" of record "${r.id}" are non-negative integers.`, at);
        else if (k.minLength !== undefined && k.maxLength !== undefined && k.minLength > k.maxLength) err('record.field-constraints', r, `Field "${field.name}" of record "${r.id}" has minLength ${k.minLength} above maxLength ${k.maxLength}.`, at);
        if (typeof k.min === 'number' && typeof k.max === 'number' && k.min > k.max) err('record.field-constraints', r, `Field "${field.name}" of record "${r.id}" has min ${k.min} above max ${k.max}.`, at);
        if ((k.trimmed !== undefined || k.minLength !== undefined) && !['string', 'any'].includes(cls)) err('record.field-constraints', r, `Field "${field.name}" of record "${r.id}" is not text, so it takes no trimmed or minLength.`, at);
        if (k.finite !== undefined && !['number', 'any'].includes(cls)) err('record.field-constraints', r, `Field "${field.name}" of record "${r.id}" is not a number, so it takes no finite.`, [...at, 'finite']);
      }
      const col = field.column;
      if (!isObj(col)) continue;
      const at = ['fields', index, 'column'];
      if (col.check !== undefined && !isEnumType(model, field.type)) err('record.column', r, `Field "${field.name}" of record "${r.id}" states column.check, but only an enum field derives a check to turn off.`, [...at, 'check']);
      if (col.check === true) err('record.column', r, `Field "${field.name}" of record "${r.id}" states column.check true; an enum field derives its check unless column.check is false, so state only false.`, [...at, 'check']);
      if (col.foreignKeyName !== undefined && field.refersTo === undefined) err('record.column', r, `Field "${field.name}" of record "${r.id}" names a foreign key but refers to nothing ("refersTo").`, [...at, 'foreignKeyName']);
      const d = col.default;
      if (isObj(d)) {
        const extra = Object.keys(d).filter((k) => k !== 'kind' && !(d.kind === 'literal' && k === 'value') && !(d.kind === 'expression' && k === 'sql'));
        if (extra.length) err('record.column', r, `The default of field "${field.name}" of record "${r.id}" is ${d.kind} and takes no ${extra.map((k) => `"${k}"`).join(', ')}.`, [...at, 'default']);
        if (d.kind === 'literal' && !(Object.hasOwn(d, 'value') && (d.value === null || ['string', 'number', 'boolean'].includes(typeof d.value)))) err('record.column', r, `The literal default of field "${field.name}" of record "${r.id}" states its "value": a string, number, boolean or null.`, [...at, 'default']);
        if (d.kind === 'expression') {
          if (!nonEmpty(d.sql)) err('record.column', r, `The expression default of field "${field.name}" of record "${r.id}" states its SQL in "sql".`, [...at, 'default']);
          else err('record.column-default-expression', r, `The default of field "${field.name}" of record "${r.id}" is raw SQL (${d.sql}); nothing checks it against the store.`, [...at, 'default'], 'warning');
        }
      }
    }

    // Unique sets named where they deviate from the convention.
    if (isObj(s) && s.uniqueNames !== undefined) {
      const sets = new Set(list(r.data.unique).filter(Array.isArray).map((u) => u.join(',')));
      if (!isObj(s.uniqueNames)) err('record.unique-name', r, `The uniqueNames of record "${r.id}" map a unique set (its fields joined by ",") to a constraint name.`, ['storage', 'uniqueNames']);
      else for (const [k, v] of Object.entries(s.uniqueNames)) {
        if (!sets.has(k)) err('record.unique-name', r, `The uniqueNames of record "${r.id}" name "${k}", which is not one of its unique sets (${[...sets].map((x) => `"${x}"`).join(', ') || 'none'}).`, ['storage', 'uniqueNames', k]);
        else if (!nonEmpty(v)) err('record.unique-name', r, `The name of unique set "${k}" of record "${r.id}" is ${JSON.stringify(v)}; it is a non-empty text.`, ['storage', 'uniqueNames', k]);
      }
    }
    if (!isObj(s)) continue;

    if (s.partition !== undefined && !partitions.has(s.partition)) err('record.storage-partition', r, `Record "${r.id}" is held in partition ${JSON.stringify(s.partition)}, which system.generation.partitions does not declare (${[...partitions.keys()].join(', ') || 'none declared'}).`, ['storage', 'partition']);

    /** @type {Set<string>} */
    const policyNames = new Set();
    list(s.rowPolicies).forEach((p, i) => {
      if (!isObj(p)) return;
      const at = ['storage', 'rowPolicies', i];
      if (typeof p.name === 'string') {
        if (policyNames.has(p.name)) err('record.row-policy', r, `Record "${r.id}" states row policy "${p.name}" twice.`, [...at, 'name']);
        policyNames.add(p.name);
      }
      const k = typeof p.kind === 'string' ? policyKinds.get(p.kind) : undefined;
      if (!k) err('record.row-policy', r, `Row policy "${p.name}" of record "${r.id}" is of kind ${JSON.stringify(p.kind)}, which system.generation.rowPolicyKinds does not declare (${[...policyKinds.keys()].join(', ') || 'none declared'}).`, [...at, 'kind']);
      if (p.field !== undefined && !byName.has(p.field)) err('record.row-policy', r, `Row policy "${p.name}" of record "${r.id}" reads field "${p.field}", which is not one of its fields.`, [...at, 'field']);
      else if (p.field === undefined && k && [k.using, k.withCheck].some((x) => typeof x === 'string' && x.includes('{column}'))) err('record.row-policy', r, `Row policy "${p.name}" of record "${r.id}" is of kind "${k.name}", whose condition reads {column}, so it names the "field" whose column that is.`, at);
    });

    list(s.checks).forEach((c, i) => {
      if (!isObj(c)) return;
      const at = ['storage', 'checks', i];
      if (!nonEmpty(c.expression)) err('record.storage-check', r, `Check ${i + 1} of record "${r.id}" states no SQL condition ("expression").`, at);
      if (c.field !== undefined && !byName.has(c.field)) err('record.storage-check', r, `Check ${i + 1} of record "${r.id}" is about field "${c.field}", which is not one of its fields.`, [...at, 'field']);
      if (c.name === undefined && c.field === undefined) err('record.storage-check', r, `Check ${i + 1} of record "${r.id}" states neither a "name" nor the "field" its conventional name is made from.`, at);
    });

    // Two records are never the same table.
    const key = `${typeof s.namespace === 'string' ? s.namespace : ''}.${tableName(model, r)}`;
    const other = tables.get(key);
    if (other) err('record.table-duplicate', r, `Record "${r.id}" is stored in table "${key.replace(/^\./, '')}", which record "${other.id}" is stored in too.`, ['storage']);
    else tables.set(key, r);
  }
  return out;
}

/**
 * The readiness rules of relational storage, for a specification that generates TypeScript over Postgres: every
 * record has a namespace and a partition, every record of a per-tenant partition a row policy, and every field a
 * column type. Empty for any other target.
 * @param {Model} model @returns {Gap[]}
 */
export function relationalReadiness(model) {
  if (!isTypescriptPostgres(model)) return [];
  /** @type {Gap[]} */
  const out = [];
  /** @param {Entity} e @param {string} code @param {string} message */
  const gap = (e, code, message) => out.push({ code, severity: 'error', message, entityId: e.id });
  const perTenant = new Set(list(generation(model).partitions).filter((p) => isObj(p) && p.perTenant === true).map((p) => p.name));
  for (const r of model.byKind.record ?? []) {
    // A target record is not in the store yet, so nothing is generated for it.
    if (r.data.realisation === 'target') continue;
    const s = isObj(r.data.storage) ? r.data.storage : {};
    if (!nonEmpty(s.namespace)) gap(r, 'ready.storage-namespace-missing', `Record "${r.id}" states no storage.namespace: the database schema its table is in.`);
    if (!nonEmpty(s.partition)) gap(r, 'ready.storage-partition-missing', `Record "${r.id}" states no storage.partition: the database that holds it.`);
    else if (perTenant.has(s.partition) && !list(s.rowPolicies).length) gap(r, 'ready.row-policy-missing', `Record "${r.id}" is held in the per-tenant partition "${s.partition}" but states no row policy (storage.rowPolicies), so nothing keeps one tenant's rows from another.`);
    for (const { field } of recordFields(r)) {
      if (columnType(model, field) === undefined) gap(r, 'ready.column-type-unresolved', `Field "${field.name}" of record "${r.id}" has no column type: state column.type, or map its type (or its representation) in system.generation.storageTypes.`);
    }
  }
  return out;
}
