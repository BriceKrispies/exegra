// Request simulation (docs/request-simulation.md): one request to a derived contract that loads from the store,
// made as a principal in a tenant against a world state, run by the Lean request step (formal/Exegra/Req/Step.lean,
// req.run) through admission, inputs, the derivation and the generic commit. This module only translates: it writes
// the specification, the world state and the request in the step's format and reads its result back.

import { call as leanCall, initLean } from './lean.js';
import { elaborateProgram, fromCore, toCore, ratText, Refusal } from './function-core.js';
import { fnTypeOf } from './function.js';
import { decodeValue, encodeTyped } from './function-value.js';
import { authAlternatives, structuredAuth } from './access.js';
import { rowPolicyKinds } from './relational-storage.js';
import { wordsOf } from './derivation.js';
import { isStoreDerivation } from './change-set.js';
import { resolveWorldState, storeRecords, storeRows } from './world-state.js';
import { checkQuery, queryText, QueryError } from './query-term.js';
import { requestStatements } from './request-sql.js';
import { databaseReactions } from './db-model.js';
import { DIALECTS, paramsText, SqlError } from './store-sql.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v @returns {any[]} */
const list = (v) => (Array.isArray(v) ? v : []);
/** @param {any} f */
const storedText = (f) => (f.optional === true ? `option<${f.type}>` : f.type);

/** Why a request cannot be simulated at all (as opposed to a refusal, which is a result). */
export class SimulationError extends Error {}

/** @param {Model} model @param {any} f @param {import('./function-core.js').TypeTable} tt */
function coreField(model, f, tt) {
  const t = fnTypeOf(model, f.type);
  if (!t) throw new SimulationError(`the type of "${f.name}" (${f.type}) is not a type the simulator knows`);
  const c = isObj(f.constraints) ? f.constraints : {};
  return {
    name: f.name, ty: tt.core(t), optional: f.optional === true, refersTo: null,
    min: typeof c.min === 'number' ? ratText(c.min) : null, max: typeof c.max === 'number' ? ratText(c.max) : null,
    minLength: Number.isInteger(c.minLength) ? c.minLength : null, maxLength: Number.isInteger(c.maxLength) ? c.maxLength : null,
  };
}

/** The access model of a world state in the step's format. @param {Model} model @param {ReturnType<typeof resolveWorldState>} st */
function accessOf(model, st) {
  const caps = (/** @type {any} */ e) => list(e.data.capabilities).filter((x) => typeof x === 'string');
  return {
    roles: (model.byKind.role ?? []).map((r) => ({ id: r.id, caps: caps(r) })),
    plans: (model.byKind.plan ?? []).map((p) => ({ id: p.id, caps: caps(p) })),
    core: (model.byKind.capability ?? []).filter((c) => c.data.core === true).map((c) => c.id),
    flags: (model.byKind.featureFlag ?? []).map((f) => ({ id: f.id, gates: list(f.data.gates), default: f.data.default === 'on' })),
    tenants: st.tenants.map((t) => ({ id: t.id, plan: t.plan ?? null, flags: Object.entries(isObj(t.flags) ? t.flags : {}).map(([k, v]) => [k, v === true]) })),
    principals: st.principals.map((p) => ({ id: p.id, scheme: p.scheme ?? 'session', roles: list(p.roles).filter(isObj).map((r) => [r.role, r.tenant ?? null]) })),
  };
}

/** The variant names of a function's errors, or null when it declares none. @param {any} sig */
const errNames = (sig) => (sig.errors ? sig.errors.variants.map((/** @type {any} */ v) => v.name) : null);

/**
 * A derived contract in the step's format.
 * @param {Model} model @param {Entity} c @param {ReturnType<typeof elaborateProgram>} p
 */
function contractOf(model, c, p) {
  const d = c.data.derivation;
  if (c.data.realisation !== 'derived' || !isStoreDerivation(d)) throw new SimulationError(`contract "${c.id}" is not a derived read or command that loads from the store (a derivation with "rows" and no load contract)`);
  const tt = p.table;
  const inputs = list(c.data.inputs).filter(isObj);
  const inputIndex = new Map(inputs.map((i, k) => [i.name, k]));
  const rows = isObj(d.rows) ? d.rows : {};
  /** @param {string} role */
  const fn = (role) => {
    const id = d[role];
    if (!p.index.has(id)) throw new SimulationError(`function "${id}" (${role}) cannot run on the Lean core: ${p.refused.get(id) ?? 'its surface checks fail'}`);
    return { id, at: /** @type {number} */ (p.index.get(id)), sig: p.sigs.get(id) };
  };
  const needs = d.needs === undefined ? undefined : fn('needs'), decide = fn('decide');
  /** @type {{record: string, fields: string[]}[]} */
  const rowParams = [];
  /** @param {any} sig */
  const args = (sig) => sig.params.map((/** @type {any} */ q) => {
    if (Object.hasOwn(rows, q.name)) {
      rowParams.push({ record: rows[q.name], fields: q.type.of.fields.map((/** @type {any} */ f) => f.name) });
      return ['rows', rowParams.length - 1];
    }
    return ['input', inputIndex.get(q.name)];
  });
  const needsArgs = needs ? args(needs.sig) : [], decideArgs = args(decide.sig);
  const inputTypes = new Map(inputs.map((i, k) => [i.name, { index: k, type: storedText(i) }]));
  const queries = list(d.loads).map((q, k) => {
    try { return checkQuery(model, q, { tt, inputs: inputTypes }).query; } catch (e) {
      if (e instanceof QueryError) throw new SimulationError(`load ${k} of contract "${c.id}": ${e.message}`);
      throw e;
    }
  });
  const decideErrs = errNames(decide.sig);
  const outs = list(c.data.outputs).filter(isObj);
  const ret = decide.sig.returns;
  const fieldAt = (/** @type {string} */ n) => ret.fields.findIndex((/** @type {any} */ f) => f.name === n);
  /** @type {any} */
  let shape;
  if (d.kind === 'command') shape = ret.k === 'struct' && ret.id !== 'change-set' ? ['struct', fieldAt('changes'), outs.map((o) => [o.name, fieldAt(o.name)])] : ['changes'];
  else shape = ret.k === 'struct' && !(outs.length === 1 && /** @type {any} */ (fnTypeOf(model, storedText(outs[0])))?.id === ret.id) ? ['fields', outs.map((o) => [o.name, fieldAt(o.name)])] : ['value', outs[0]?.name];
  const kinds = rowPolicyKinds(model);
  const auth = structuredAuth(c);
  return {
    id: c.id,
    alts: authAlternatives(auth).map(({ a }) => ({ scheme: a.scheme, membership: a.membership ?? null, requires: list(a.requires), roles: list(a.roles) })),
    inputs: inputs.map((i) => coreField(model, i, tt)),
    tenantScoped: c.data.tenantScope === 'request',
    rowAccess: list(c.data.rowAccess).filter(isObj).flatMap((r) => {
      const means = kinds.get(r.kind)?.means?.equals;
      return means === 'tenant' || means === 'principal' ? [{ record: r.record, field: r.field, means }] : [];
    }),
    deriv: {
      command: d.kind === 'command', needs: needs ? needs.at : null, needsArgs, needsErrs: needs ? errNames(needs.sig) : null, queries,
      decide: decide.at, decideArgs, decideErrs, rowParams,
      insufficient: d.insufficient !== undefined && decideErrs ? decideErrs.indexOf(d.insufficient) : null,
      needRounds: d.needRounds ?? 0, retries: d.retries ?? 0, shape,
      conflict: d.conflict ?? 'conflict', fault: d.fault ?? 'fault',
    },
  };
}

/**
 * The inputs of a request in the core's value format, by the contract's input order. An input that is missing or
 * not of its type is sent as a value no type decodes, so the step refuses it at its input phase; `notes` says why.
 * @param {Model} model @param {Entity} c @param {Record<string, any>} given @param {import('./function-core.js').TypeTable} tt
 */
function requestInputs(model, c, given, tt) {
  /** @type {string[]} */
  const notes = [];
  for (const k of Object.keys(given)) if (!list(c.data.inputs).some((i) => i?.name === k)) notes.push(`"${k}" is not an input of contract "${c.id}"`);
  const inputs = list(c.data.inputs).filter(isObj).map((i) => {
    const t = /** @type {any} */ (fnTypeOf(model, storedText(i)));
    const v = Object.hasOwn(given, i.name) ? given[i.name] : null;
    if (v === null && i.optional !== true) { notes.push(`input ${i.name} is missing`); return { $invalid: 'missing' }; }
    try {
      return toCore(tt, t, decodeValue(t, v, `input ${i.name}`));
    } catch (e) {
      notes.push(/** @type {Error} */ (e).message);
      return { $invalid: /** @type {Error} */ (e).message };
    }
  });
  return { inputs, notes };
}

/**
 * Everything req.run reads, for one request.
 * @param {Model} model
 * @param {{contract: string, input?: Record<string, any>, as?: string, tenant?: string, state: string}} rq
 */
export function simulationInput(model, rq) {
  const c = model.entities.get(rq.contract);
  if (c?.kind !== 'contract') throw new SimulationError(`"${rq.contract}" is not a contract`);
  const ws = model.entities.get(rq.state);
  if (ws?.kind !== 'worldState') throw new SimulationError(`"${rq.state}" is not a world state`);
  let p;
  try { p = elaborateProgram(model); } catch (e) { if (e instanceof Refusal) throw new SimulationError(e.message); throw e; }
  const contract = contractOf(model, c, p);
  const st = resolveWorldState(model, ws);
  const { records } = storeRecords(model, p.table);
  const { store, problems } = storeRows(model, p.table, records, st);
  if (problems.length) throw new SimulationError(`world state "${ws.id}" cannot be simulated: ${problems.map((x) => x.message).join(' ')}`);
  const given = isObj(rq.input) ? /** @type {Record<string, any>} */ (rq.input) : {};
  const { inputs, notes } = requestInputs(model, c, given, p.table);
  // The tenant input, when the contract names one, carries the tenant the request is made in.
  const ti = c.data.tenantInput;
  const tenant = typeof ti === 'string' && typeof given[ti] === 'string' ? given[ti] : rq.tenant ?? null;
  return {
    input: {
      program: p.program, records, access: accessOf(model, st), contracts: [contract], store,
      request: { contract: c.id, principal: rq.as ?? null, tenant, inputs },
    },
    notes, contract: c, tenant,
  };
}

/** A cell of the step's JSON as text. @param {any} c */
const cellText = (c) => (c === 'Absent' ? 'absent' : isObj(c) ? ('Text' in c ? JSON.stringify(c.Text) : String(Object.values(c)[0])) : JSON.stringify(c));
/** @param {any[]} cs */
const cellsText = (cs) => list(cs).map(([n, c]) => `${n} ${cellText(c)}`).join(', ');
/** @param {any} n */
const needText = (n) => `${n.record}.${n.field} = ${cellText(n.value)}`;
/** @param {any} w */
const writeText = (w) => (w.op === 'insert' ? `insert ${w.record} {${cellsText(w.row)}}`
  : w.op === 'update' ? `update ${w.record} [${cellsText(w.key)}] set {${cellsText(w.set)}}${w.version === null ? '' : ` at version ${w.version}`}`
  : w.op === 'upsert' ? `upsert ${w.record} {${cellsText(w.row)}} else set {${cellsText(w.set)}}`
  : `delete ${w.record} [${cellsText(w.key)}]`);

/** @typedef {{contract: string, input?: Record<string, any>, as?: string, tenant?: string, state: string}} RequestSpec */

/** One request on the Lean request step: its result, what the step was given and what it answered. @param {Model} model @param {RequestSpec} rq */
function runRequest(model, rq) {
  const sim = simulationInput(model, rq);
  const { notes, contract: c, tenant } = sim;
  initLean();
  const r = leanCall('req.run', sim.input);
  if (!r.ok) throw new SimulationError(/** @type {any} */ (r).error);
  const out = /** @type {any} */ (r).value;
  const outputs = new Map(list(c.data.outputs).filter(isObj).map((o) => [o.name, o]));
  /** @type {any} */
  const outcome = { ...out.outcome };
  if (outcome.kind === 'ok') {
    outcome.response = Object.fromEntries(outcome.response.map((/** @type {[string, any]} */ [n, v]) => {
      const o = outputs.get(n);
      const t = o ? fnTypeOf(model, storedText(o)) : undefined;
      return [n, t ? encodeTyped(t, fromCore(t, v)) : v];
    }));
  }
  if (outcome.kind === 'error') {
    // A variant of decide's errors is the contract error of the same words.
    const e = list(c.data.errors).find((x) => isObj(x) && wordsOf(x.name) === wordsOf(outcome.name));
    outcome.error = e ? e.name : outcome.name;
  }
  const result = {
    contract: c.id, principal: rq.as ?? null, tenant, state: rq.state, outcome,
    loads: list(c.data.derivation?.loads).map(queryText),
    admission: out.admission, rounds: out.rounds.map((/** @type {any} */ x) => ({ needs: x.needs.map(needText), loaded: x.loaded.map((/** @type {any} */ row) => `${row.record}${row.tenant ? `@${row.tenant}` : ''} ${row.values.map((/** @type {any} */ [n, v]) => `${n}=${JSON.stringify(v)}`).join(' ')}`), note: x.note })),
    conflicts: out.conflicts,
    proposed: out.proposed ? out.proposed.writes.map(writeText) : null,
    committed: out.committed ? out.committed.writes.map(writeText) : null,
    commitError: out.commitError,
    queued: out.queued.map((/** @type {any} */ q) => `${q.kind} ${q.name} {${cellsText(q.payload)}}`),
    storeChanged: out.storeChanged,
    store: out.store,
    ...(notes.length ? { inputNotes: notes } : {}),
  };
  return { result, sim, out };
}

/**
 * Run one request on the Lean request step. With `opts.backend` (sqlite or postgres) the result also holds the SQL
 * the request sends on that backend, statement by statement with its store operation (docs/store-sql.md), and, when
 * the specification imports the backend's model library, what the library's model does with each statement. With
 * `opts.concurrent`, a second request runs against the same world state and the model is given the two requests'
 * statements interleaved (`opts.schedule`, by default alternating).
 * @param {Model} model @param {RequestSpec} rq
 * @param {{backend?: string, concurrent?: RequestSpec, schedule?: number[]}} [opts]
 */
export function simulateRequest(model, rq, opts = {}) {
  const first = runRequest(model, rq);
  /** @type {any} */
  const result = first.result;
  if (opts.backend !== undefined) {
    const dialect = /** @type {import('./store-sql.js').Dialect} */ (opts.backend);
    if (!DIALECTS.includes(dialect)) throw new SimulationError(`the backend is ${DIALECTS.join(' or ')}, not ${JSON.stringify(opts.backend)}`);
    const runs = [first, ...(opts.concurrent ? [runRequest(model, opts.concurrent)] : [])];
    const specs = [rq, ...(opts.concurrent ? [opts.concurrent] : [])];
    let sqls;
    try {
      sqls = runs.map((x, i) => requestStatements(model, x.sim, x.out, isObj(specs[i].input) ? /** @type {any} */ (specs[i].input) : {}, dialect));
    } catch (e) {
      if (e instanceof SqlError) throw new SimulationError(`the SQL of the request: ${e.message}`);
      throw e;
    }
    const reactions = databaseReactions(model, dialect, sqls.map((x, i) => ({ label: `request ${i + 1}`, statements: x.statements, wraps: x.transaction.wraps, isolation: x.transaction.isolation })), { schedule: opts.schedule });
    result.sql = {
      backend: dialect,
      requests: sqls.map((x, i) => ({
        contract: runs[i].result.contract, principal: runs[i].result.principal, tenant: runs[i].result.tenant, outcome: runs[i].result.outcome,
        transaction: x.transaction,
        statements: x.statements.map((st) => ({ n: st.n, phase: st.phase, operation: st.operation, sql: st.sql, params: st.params.map((p) => p.value === null ? null : typeof p.value === 'bigint' ? String(p.value) : p.value), paramsText: paramsText(st, dialect), rows: st.rows })),
      })),
      model: reactions,
      ...(reactions ? {} : { modelNote: `the specification imports no ${dialect} model library, so no reaction is shown` }),
    };
    if (opts.concurrent) result.concurrent = runs[1].result;
  }
  return { ...result, tree: renderTree(result) };
}

/**
 * One query term with its output, against a world state, as a principal in a tenant. A contract, when given, lends
 * its row access and tenant scope; without one the query is scoped to the tenant when one is given.
 * @param {Model} model
 * @param {{query: any, state: string, as?: string, tenant?: string, contract?: string}} rq
 */
export function simulateQuery(model, rq) {
  const ws = model.entities.get(rq.state);
  if (ws?.kind !== 'worldState') throw new SimulationError(`"${rq.state}" is not a world state`);
  const c = rq.contract === undefined ? undefined : model.entities.get(rq.contract);
  if (rq.contract !== undefined && c?.kind !== 'contract') throw new SimulationError(`"${rq.contract}" is not a contract`);
  let p;
  try { p = elaborateProgram(model); } catch (e) { if (e instanceof Refusal) throw new SimulationError(e.message); throw e; }
  let checked;
  try { checked = checkQuery(model, rq.query, { tt: p.table, output: true }); } catch (e) {
    if (e instanceof QueryError) throw new SimulationError(`the query${e.at.length ? ` at ${e.at.join('.')}` : ''}: ${e.message}`);
    throw e;
  }
  const st = resolveWorldState(model, ws);
  const { records } = storeRecords(model, p.table);
  const { store, problems } = storeRows(model, p.table, records, st);
  if (problems.length) throw new SimulationError(`world state "${ws.id}" cannot be simulated: ${problems.map((x) => x.message).join(' ')}`);
  const kinds = rowPolicyKinds(model);
  const rowAccess = c ? list(c.data.rowAccess).filter(isObj).flatMap((r) => {
    const means = kinds.get(r.kind)?.means?.equals;
    return means === 'tenant' || means === 'principal' ? [{ record: r.record, field: r.field, means }] : [];
  }) : [];
  const select = checked.select ?? { query: checked.query, cols: checked.sources.flatMap((s, i) => list(/** @type {any} */ (model.entities.get(s.record))?.data.fields).filter(isObj).map((f) => [`${s.alias}.${f.name}`, i, f.name])), groupBy: [], aggs: [] };
  const columns = checked.columns ?? checked.sources.flatMap((s) => list(/** @type {any} */ (model.entities.get(s.record))?.data.fields).filter(isObj).map((f) => ({ name: `${s.alias}.${f.name}`, type: fnTypeOf(model, f.type) })));
  initLean();
  const r = leanCall('req.query', {
    program: p.program, records, store, query: select, principal: rq.as ?? null, tenant: rq.tenant ?? null,
    tenantScoped: c ? c.data.tenantScope === 'request' : rq.tenant !== undefined, rowAccess,
  });
  if (!r.ok) throw new SimulationError(/** @type {any} */ (r).error);
  const out = /** @type {any} */ (r).value;
  const types = new Map(columns.map((x) => [x.name, x.type]));
  const rows = out.rows.map((/** @type {[string, any][]} */ row) => Object.fromEntries(row.map(([n, v]) => {
    const t = types.get(n);
    return [n, v === null ? null : t ? encodeTyped(t, fromCore(t, v)) : v];
  })));
  const text = queryText(rq.query);
  const lines = [`query ${text}`, `as ${rq.as ?? 'anonymous'}${rq.tenant ? ` in ${rq.tenant}` : ''} on ${rq.state}${c ? ` with the row access of ${c.id}` : ''}`,
    `read ${out.read.length} row${out.read.length === 1 ? '' : 's'}, ${rows.length} result${rows.length === 1 ? '' : 's'}`,
    ...rows.map((/** @type {any} */ x) => `  ${Object.entries(x).map(([n, v]) => `${n} ${JSON.stringify(v)}`).join(', ')}`)];
  return { query: text, state: rq.state, principal: rq.as ?? null, tenant: rq.tenant ?? null, rows, read: out.read.length, tree: lines.join('\n') };
}

/**
 * The phases of a simulated request as an indented tree.
 * @param {any} r a result of simulateRequest without its tree
 */
export function renderTree(r) {
  const lines = [`request ${r.contract} as ${r.principal ?? 'anonymous'}${r.tenant ? ` in ${r.tenant}` : ''} on ${r.state}`];
  const o = r.outcome;
  /** @param {string} s @param {boolean} [last] */
  const top = (s, last = false) => lines.push(`${last ? '`-' : '|-'} ${s}`);
  /** @param {string} s @param {boolean} [lastTop] */
  const sub = (s, lastTop = false) => lines.push(`${lastTop ? '  ' : '| '}   ${s}`);
  const a = r.admission;
  const refusedAt = o.kind === 'refused' ? o.phase : null;
  if (refusedAt === 'contract') { top(`refused: ${o.why}`, true); return lines.join('\n'); }
  if (a.admitted) top(`1 admission: admitted by alternative ${a.alternative}${a.via.length ? ` via ${a.via.join(', ')}` : ''}`);
  else {
    top(`1 admission: refused`, true);
    if (a.refusals.length) for (const [i, w] of a.refusals) sub(`alternative ${i}: ${w}`, true);
    else sub(o.why, true);
    return lines.join('\n');
  }
  if (refusedAt === 'inputs') {
    // The simulator's own reading of the inputs says more than the step's refusal of the placeholder it was sent.
    top('2 inputs: refused', true);
    for (const n of r.inputNotes?.length ? r.inputNotes : [o.why]) sub(n, true);
    return lines.join('\n');
  }
  top('2 inputs: valid');
  top(`3 derivation: ${r.rounds.length} round${r.rounds.length === 1 ? '' : 's'}${r.conflicts ? `, ${r.conflicts} conflict${r.conflicts === 1 ? '' : 's'} retried` : ''}`);
  r.rounds.forEach((/** @type {any} */ x, /** @type {number} */ i) => {
    sub(`round ${i + 1}: needs ${x.needs.join('; ') || 'none'}`);
    for (const l of r.loads ?? []) sub(`  query ${l}`);
    sub(`  loaded ${x.loaded.length} row${x.loaded.length === 1 ? '' : 's'} -> ${x.note}`);
    for (const l of x.loaded) sub(`    ${l}`);
  });
  if (r.proposed) {
    const ok = r.committed !== null;
    top(`4 commit: ${ok ? `${r.committed.length} write${r.committed.length === 1 ? '' : 's'} applied atomically` : `refused, nothing written: ${r.commitError}`}`);
    for (const w of r.proposed) sub(w);
  } else top('4 commit: nothing to commit');
  if (o.kind === 'ok') {
    top(`5 response: ok ${Object.entries(o.response).map(([n, v]) => `${n} ${JSON.stringify(v)}`).join(', ')}`, true);
    for (const q of r.queued) sub(`queued ${q} (not dispatched)`, true);
  } else top(`5 response: error ${o.error}: ${o.why}`, true);
  if (r.sql) {
    const last = lines.length - 1;
    // The response is no longer the last branch: the SQL follows it.
    lines[last] = lines[last].replace(/^`-/, '|-');
    for (let i = lines.length - 1; i > 0 && lines[i].startsWith('    '); i--) lines[i] = `|${lines[i].slice(1)}`;
    lines.push(...sqlTree(r.sql));
  }
  return lines.join('\n');
}

/** The SQL of a simulated request as the last branch of its tree. @param {any} q */
export function sqlTree(q) {
  const out = [];
  const m = q.model;
  const two = q.requests.length > 1;
  const n = q.requests.reduce((a, x) => a + x.statements.length, 0);
  out.push(`\`- sql on ${q.backend}: ${n} statement${n === 1 ? '' : 's'}${m ? `; model ${m.library.namespace} (import ${m.library.id}) reacts` : `; ${q.modelNote}`}`);
  const pad = '     ';
  if (m && m.rows.length) out.push(`${pad}model rows: ${m.rows.map((x) => `${x.key} = ${x.row}`).join(', ')}`);
  if (two) q.requests.forEach((x, i) => out.push(`${pad}request ${i + 1}: ${x.contract} as ${x.principal ?? 'anonymous'}${x.tenant ? ` in ${x.tenant}` : ''} -> ${x.outcome.kind}${x.outcome.error ? ` ${x.outcome.error}` : ''} when it runs alone`));
  /** @param {any} st @param {number} ri @param {any} [rx] */
  const one = (st, ri, rx) => {
    out.push(`${pad}${two ? `${ri + 1}.` : ''}${st.n} ${st.operation}`);
    out.push(`${pad}    ${st.sql}`);
    if (st.paramsText) out.push(`${pad}    params ${st.paramsText}`);
    if (rx) for (const t of rx.reaction.length ? rx.reaction : ['no answer from the model']) out.push(`${pad}    db: ${t}`);
  };
  if (m) {
    for (const rx of m.reactions) {
      const st = rx.n ? q.requests[rx.request - 1].statements[rx.n - 1] : { n: '-', operation: rx.operation, sql: rx.sql, paramsText: '' };
      one(st, rx.request - 1, rx);
    }
    // Statements the interleaving never sent (their request failed first).
    q.requests.forEach((x, ri) => { for (const st of x.statements) if (!m.reactions.some((/** @type {any} */ y) => y.request === ri + 1 && y.n === st.n)) { one(st, ri); out.push(`${pad}    db: not sent: the request failed before it`); } });
  } else q.requests.forEach((x, ri) => x.statements.forEach((st) => one(st, ri)));
  return out;
}
