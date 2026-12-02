// World states (docs/request-simulation.md, section 3): named states of a system's data that a request is simulated
// against. A state is resolved through basedOn, its rows are converted to the store's values, and the Lean store
// (formal/Exegra/Req/Store.lean, req.checkState) checks every record rule on them, the same check the commit makes.
//
//   world-state.based-on   basedOn names a world state and the chain has no cycle
//   world-state.row        a row is of a record the store holds, names only its fields, with values of their types
//   world-state.tenant     a principal's role or a row names a tenant of the state; a tenant's plan and flags exist
//   world-state.rule       the rows satisfy every record rule: required fields, key, unique sets, references within
//                          the tenant, constraints and the tenant of each row

import { call as leanCall, initLean } from './lean.js';
import { TypeTable, toCore, ratText, Refusal } from './function-core.js';
import { fnTypeOf } from './function.js';
import { decodeValue } from './function-value.js';
import { rowPolicyKinds } from './relational-storage.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/** @typedef {import('./types.js').Diagnostic} Diagnostic */

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v @returns {any[]} */
const list = (v) => (Array.isArray(v) ? v : []);

/** The surface type of a record field as stored: option<T> when optional. @param {Model} model @param {any} f */
const storedType = (model, f) => fnTypeOf(model, f.optional === true ? `option<${f.type}>` : f.type);

/** The per-tenant partitions of the system. @param {Model} model @returns {Set<string>} */
function perTenantPartitions(model) {
  const g = model.system?.data?.generation;
  return new Set(list(g?.partitions).filter((p) => isObj(p) && p.perTenant === true).map((p) => p.name));
}

/**
 * The records of the store in the request step's format, with core field types. A record with a field outside the
 * core is left out, with the reason.
 * @param {Model} model @param {TypeTable} tt
 * @returns {{records: any[], skipped: Map<string, string>}}
 */
export function storeRecords(model, tt) {
  const perTenant = perTenantPartitions(model);
  const kinds = rowPolicyKinds(model);
  /** @type {any[]} */
  const records = [];
  /** @type {Map<string, string>} */
  const skipped = new Map();
  for (const r of model.byKind.record ?? []) {
    try {
      const fields = list(r.data.fields).filter(isObj).map((f) => {
        const t = fnTypeOf(model, f.type);
        if (!t) throw new Refusal(`the type of field "${f.name}" (${f.type}) is not a type the store holds`);
        const c = isObj(f.constraints) ? f.constraints : {};
        const refersTo = typeof f.refersTo === 'string' && model.entities.get(f.refersTo)?.kind === 'record' ? f.refersTo : null;
        return {
          name: f.name, ty: tt.core(t), optional: f.optional === true, refersTo,
          min: typeof c.min === 'number' ? ratText(c.min) : null, max: typeof c.max === 'number' ? ratText(c.max) : null,
          minLength: Number.isInteger(c.minLength) ? c.minLength : null, maxLength: Number.isInteger(c.maxLength) ? c.maxLength : null,
        };
      });
      const storage = isObj(r.data.storage) ? r.data.storage : {};
      // Only policies that govern reads apply to load; write-side policies are not simulated yet.
      const policies = list(storage.rowPolicies).filter((p) => isObj(p) && (p.for === undefined || p.for === 'all' || p.for === 'select'))
        .flatMap((p) => {
          const means = kinds.get(p.kind)?.means?.equals;
          return means === 'tenant' || means === 'principal' ? [{ name: p.name, field: p.field, means, restrictive: p.mode === 'restrictive' }] : [];
        });
      records.push({
        id: r.id, perTenant: perTenant.has(storage.partition), fields, key: list(r.data.key),
        unique: list(r.data.unique).filter(Array.isArray), version: typeof r.data.version === 'string' ? r.data.version : null, policies,
      });
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      skipped.set(r.id, e.message);
    }
  }
  return { records, skipped };
}

/** The world states of a model. @param {Model} model @returns {Entity[]} */
export const worldStates = (model) => model.byKind.worldState ?? [];

/**
 * A world state with its basedOn chain applied: rows replace the base's rows of the same record, tenant and key,
 * principals and tenants those of the same id. Throws with the problem when the chain is broken.
 * @param {Model} model @param {Entity} ws
 * @returns {{rows: {record: string, row: any, from: string, index: number}[], principals: any[], tenants: any[]}}
 */
export function resolveWorldState(model, ws) {
  /** @type {Entity[]} */
  const chain = [];
  for (let e = ws; e; ) {
    if (chain.includes(e)) throw new Error(`the basedOn chain of world state "${ws.id}" has a cycle (${[...chain, e].map((x) => x.id).join(' -> ')})`);
    chain.unshift(e);
    const b = e.data.basedOn;
    if (b === undefined) break;
    const next = model.entities.get(b);
    if (next?.kind !== 'worldState') throw new Error(`world state "${e.id}" is based on ${JSON.stringify(b)}, which is not a world state`);
    e = next;
  }
  /** @type {{record: string, row: any, from: string, index: number}[]} */
  const rows = [];
  /** @type {Map<string, any>} */
  const principals = new Map(), tenants = new Map();
  for (const e of chain) {
    for (const [record, rs] of Object.entries(isObj(e.data.rows) ? e.data.rows : {})) {
      const key = list(model.entities.get(record)?.data?.key);
      const same = (/** @type {any} */ a, /** @type {any} */ b) => key.length > 0 && a.tenant === b.tenant && key.every((k) => JSON.stringify(a[k]) === JSON.stringify(b[k]));
      list(rs).forEach((row, index) => {
        const entry = { record, row, from: e.id, index };
        const i = isObj(row) ? rows.findIndex((x) => x.record === record && isObj(x.row) && x.from !== e.id && same(x.row, row)) : -1;
        if (i >= 0) rows[i] = entry;
        else rows.push(entry);
      });
    }
    for (const p of list(e.data.principals).filter(isObj)) principals.set(p.id, p);
    for (const t of list(e.data.tenants).filter(isObj)) tenants.set(t.id, t);
  }
  return { rows, principals: [...principals.values()], tenants: [...tenants.values()] };
}

/**
 * The rows of a resolved world state as the request step's store, each value decoded against its field's type
 * and written in the core's value format. Problems are returned, not thrown, each with the row it is about.
 * @param {Model} model @param {TypeTable} tt @param {any[]} records @param {ReturnType<typeof resolveWorldState>} st
 * @returns {{store: any[], problems: {code: string, message: string, from: string, at: (string|number)[]}[]}}
 */
export function storeRows(model, tt, records, st) {
  const byId = new Map(records.map((r) => [r.id, r]));
  const tenantIds = new Set(st.tenants.map((t) => t.id));
  /** @type {any[]} */
  const store = [];
  /** @type {{code: string, message: string, from: string, at: (string|number)[]}[]} */
  const problems = [];
  for (const { record, row, from, index } of st.rows) {
    const at = ['rows', record, index];
    const lbl = `row ${index + 1} of ${record} in world state "${from}"`;
    const rec = byId.get(record);
    const recEntity = model.entities.get(record);
    if (!rec) {
      problems.push({ code: 'world-state.row', message: recEntity?.kind === 'record' ? `The store does not hold record "${record}", so ${lbl} cannot be simulated.` : `${lbl[0].toUpperCase()}${lbl.slice(1)} is of "${record}", which is not a record.`, from, at });
      continue;
    }
    if (!isObj(row)) { problems.push({ code: 'world-state.row', message: `${lbl[0].toUpperCase()}${lbl.slice(1)} is not an object of field values.`, from, at }); continue; }
    if (row.tenant !== undefined && !tenantIds.has(row.tenant)) {
      problems.push({ code: 'world-state.tenant', message: `${lbl[0].toUpperCase()}${lbl.slice(1)} is held by tenant ${JSON.stringify(row.tenant)}, which is not a tenant of the state.`, from, at: [...at, 'tenant'] });
      continue;
    }
    const fieldDefs = new Map(list(recEntity?.data?.fields).filter(isObj).map((f) => [f.name, f]));
    /** @type {any[]} */
    const values = [];
    let ok = true;
    for (const [n, v] of Object.entries(row)) {
      if (n === 'tenant') continue;
      const f = fieldDefs.get(n);
      if (!f) { problems.push({ code: 'world-state.row', message: `${lbl[0].toUpperCase()}${lbl.slice(1)} sets "${n}", which is not a field of record "${record}".`, from, at: [...at, n] }); ok = false; continue; }
      const t = /** @type {import('./function-value.js').FnType} */ (storedType(model, f));
      try {
        values.push([n, toCore(tt, t, decodeValue(t, v, `${lbl}, field ${n}`))]);
      } catch (e) {
        problems.push({ code: 'world-state.row', message: `${/** @type {Error} */ (e).message}.`, from, at: [...at, n] });
        ok = false;
      }
    }
    // An optional field left out is absent.
    for (const f of fieldDefs.values()) if (f.optional === true && !Object.hasOwn(row, f.name)) values.push([f.name, null]);
    if (ok) store.push({ record, tenant: row.tenant ?? null, values });
  }
  return { store, problems };
}

/** A principal's roles and a tenant's plan and flags name what the specification declares. @param {Model} model @param {Entity} ws */
function accessProblems(model, ws) {
  /** @type {{message: string, at: (string|number)[]}[]} */
  const out = [];
  const st = resolveWorldState(model, ws);
  const tenantIds = new Set(st.tenants.map((t) => t.id));
  list(ws.data.principals).forEach((p, i) => {
    list(p?.roles).forEach((r, j) => {
      if (isObj(r) && r.tenant !== undefined && !tenantIds.has(r.tenant)) out.push({ message: `Principal "${p.id}" of world state "${ws.id}" holds role "${r.role}" in tenant ${JSON.stringify(r.tenant)}, which is not a tenant of the state.`, at: ['principals', i, 'roles', j, 'tenant'] });
    });
  });
  list(ws.data.tenants).forEach((t, i) => {
    for (const f of Object.keys(isObj(t?.flags) ? t.flags : {})) {
      if (model.entities.get(f)?.kind !== 'featureFlag') out.push({ message: `Tenant "${t.id}" of world state "${ws.id}" sets flag "${f}", which is not a feature flag.`, at: ['tenants', i, 'flags', f] });
      else if (typeof t.flags[f] !== 'boolean') out.push({ message: `Tenant "${t.id}" of world state "${ws.id}" sets flag "${f}" to ${JSON.stringify(t.flags[f])}; it is true or false.`, at: ['tenants', i, 'flags', f] });
    }
  });
  return out;
}

/**
 * Every world state of a model is resolved, converted and checked against the record rules on the Lean store.
 * @param {Model} model @returns {Diagnostic[]}
 */
export function checkWorldStates(model) {
  const all = worldStates(model);
  if (!all.length) return [];
  /** @type {Diagnostic[]} */
  const out = [];
  /** @param {Entity} ws @param {string} code @param {string} message @param {(string|number)[]} [at] */
  const push = (ws, code, message, at = []) => out.push({ code, severity: 'error', message, entityId: ws.id, loc: ws.loc, path: [...ws.path, ...at] });
  const tt = new TypeTable();
  const { records } = storeRecords(model, tt);
  for (const ws of all) {
    let st;
    try {
      st = resolveWorldState(model, ws);
    } catch (e) {
      push(ws, 'world-state.based-on', `${/** @type {Error} */ (e).message[0].toUpperCase()}${/** @type {Error} */ (e).message.slice(1)}.`, ['basedOn']);
      continue;
    }
    for (const p of accessProblems(model, ws)) push(ws, 'world-state.tenant', p.message, p.at);
    const { store, problems } = storeRows(model, tt, records, st);
    // A problem in a base state is reported on the base, once.
    for (const p of problems) if (p.from === ws.id) push(ws, p.code, p.message, p.at);
    if (problems.length) continue;
    const r = checkState(tt, records, store);
    if (!r.ok) { push(ws, 'world-state.rule', `The Lean store could not check world state "${ws.id}": ${r.error}.`); continue; }
    for (const v of r.violations) push(ws, 'world-state.rule', `World state "${ws.id}" breaks a ${v.rule} rule of record "${v.record}"${v.row ? ` at ${v.row}` : ''}: ${v.detail}.`, ['rows', v.record]);
  }
  return out;
}

/**
 * The record rules a store breaks, from the Lean store.
 * @param {TypeTable} tt @param {any[]} records @param {any[]} store
 * @returns {{ok: true, violations: {rule: string, record: string, field: string, row: string, detail: string}[]} | {ok: false, error: string}}
 */
export function checkState(tt, records, store) {
  initLean();
  const r = leanCall('req.checkState', { program: { types: tt.types, fns: [] }, records, store });
  if (!r.ok) return { ok: false, error: /** @type {any} */ (r).error };
  return { ok: true, violations: /** @type {any} */ (r).value?.violations ?? [] };
}
