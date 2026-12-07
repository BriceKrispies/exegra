// The statements a simulated request sends to its database (docs/store-sql.md): from the Lean request step's result
// (src/core/request-sim.js), the store operations of each phase (the needs and query terms each round loads, the
// writes the commit applies) and the transaction around them, each lowered to the SQL of one backend
// (src/core/store-sql.js) with the rows it touches, which src/core/db-model.js maps onto the model libraries.

import { call as leanCall } from './lean.js';
import { TypeTable } from './function-core.js';
import { checkQuery, queryText } from './query-term.js';
import { storeSchema, lowerQuery, lowerNeed, lowerWrite, lowerControl, plainOfCore, plainOfCell } from './store-sql.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./store-sql.js').Dialect} Dialect */
/**
 * @typedef {{n: number, phase: 'begin'|'load'|'commit'|'end', operation: string, kind: string, sql: string,
 *   params: import('./store-sql.js').Param[], rows: string[], records?: string[], write?: boolean, lock?: string|null,
 *   attempt: number}} Statement
 * `rows` the rows the statement reads or writes (record[tenant, key]); `records` for a read, the records whose columns
 * it selects, in order.
 */

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v @returns {any[]} */
const list = (v) => (Array.isArray(v) ? v : []);
/** @param {any} c */
const cellText = (c) => { const v = plainOfCell(c); return v === null ? 'absent' : JSON.stringify(v); };

/** A row's identity, as the model libraries map rows: record[tenant, key values]. @param {string} record @param {string|null} tenant @param {any[]} key */
export const rowLabel = (record, tenant, key) => `${record}[${[...(tenant ? [tenant] : []), ...key.map((k) => String(k))].join(', ')}]`;

/** The write as one line, as the phase tree writes it. @param {any} w */
export function writeOperation(w) {
  const cells = (/** @type {any[]} */ cs) => list(cs).map(([n, c]) => `${n} ${cellText(c)}`).join(', ');
  if (w.op === 'insert') return `insert ${w.record} {${cells(w.row)}}`;
  if (w.op === 'update') return `update ${w.record} [${cells(w.key)}] set {${cells(w.set)}}${w.version === null || w.version === undefined ? '' : ` at version ${w.version}`}`;
  if (w.op === 'upsert') return `upsert ${w.record} {${cells(w.row)}} else set {${cells(w.set)}}`;
  return `delete ${w.record} [${cells(w.key)}]`;
}

/**
 * The statements of one simulated request, for one backend.
 * @param {Model} model
 * @param {{input: any, contract: any}} sim what simulationInput gave: the step's input and the contract entity
 * @param {any} out the step's result (req.run)
 * @param {Record<string, any>} given the request's inputs by name, as given
 * @param {Dialect} dialect
 * @returns {{statements: Statement[], transaction: {isolation: string|null, wraps: boolean}}}
 */
export function requestStatements(model, sim, out, given, dialect) {
  const schema = storeSchema(model);
  const c = sim.contract;
  const d = c.data.derivation;
  const step = sim.input;
  const sc = step.contracts[0];
  const tenant = step.request.tenant ?? null;
  const ctx = { tenant, principal: step.request.principal ?? null, tenantScoped: sc.tenantScoped === true, rowAccess: list(sc.rowAccess) };
  const inputs = new Map(list(c.data.inputs).filter(isObj).map((i) => [i.name, { value: Object.hasOwn(given, i.name) ? given[i.name] : null, type: i.type, optional: i.optional === true }]));
  const command = d.kind === 'command';
  const isolation = isObj(d.transaction) && typeof d.transaction.isolation === 'string' ? d.transaction.isolation : null;
  const wraps = command || isObj(d.transaction);
  const locking = list(d.loads).some((q) => q?.lock !== undefined);
  const keyOf = (/** @type {string} */ record) => schema.tables.get(record)?.key ?? [];
  const tableOf = (/** @type {string} */ record) => /** @type {any} */ (schema.tables.get(record));

  /** The identity of a stored row of the step's JSON. @param {any} r */
  const storedLabel = (r) => {
    const t = tableOf(r.record);
    const vals = new Map(r.values);
    return rowLabel(r.record, r.tenant, keyOf(r.record).map((k) => plainOfCore(t.columns.find((/** @type {any} */ x) => x.field === k), vals.get(k))));
  };
  /** The rows a query term reads, from the Lean core: its tuples' rows, in store order. @param {any} q */
  const queryRows = (q) => {
    const checked = checkQuery(model, q, { tt: new TypeTable(), inputs: new Map([...inputs].map(([n, i], k) => [n, { index: k, type: i.optional ? `option<${i.type}>` : i.type }])) });
    const cols = checked.sources.flatMap((s, i) => keyOf(s.record).map((k) => [`${i}.${k}`, i, k]));
    const r = leanCall('req.query', {
      program: step.program, records: step.records, store: step.store, query: { query: checked.query, cols, groupBy: [], aggs: [] },
      principal: ctx.principal, tenant, tenantScoped: ctx.tenantScoped, rowAccess: ctx.rowAccess,
      inputs: sc.inputs, inputValues: step.request.inputs,
    });
    if (!r.ok) throw new Error(`the rows of a query term: ${/** @type {any} */ (r).error}`);
    const seen = new Set();
    for (const row of /** @type {any} */ (r).value.rows) {
      const m = new Map(row);
      checked.sources.forEach((s, i) => {
        const t = tableOf(s.record);
        seen.add(rowLabel(s.record, t.tenant ? tenant : null, keyOf(s.record).map((k) => plainOfCore(t.columns.find((/** @type {any} */ x) => x.field === k), m.get(`${i}.${k}`)))));
      });
    }
    return [...seen];
  };
  /** The row a write touches. @param {any} w */
  const writeRow = (w) => {
    const t = tableOf(w.record);
    const cells = new Map(list(w.op === 'insert' || w.op === 'upsert' ? w.row : w.key));
    return rowLabel(w.record, t.tenant ? tenant : null, keyOf(w.record).map((k) => plainOfCell(cells.get(k))));
  };

  /** @type {Statement[]} */
  const statements = [];
  /** @param {Omit<Statement, 'n'|'sql'|'params'> & {l: {sql: string, params: any[]}}} s */
  const push = ({ l, ...s }) => statements.push({ n: statements.length + 1, sql: l.sql, params: l.params, ...s });

  const rounds = list(out.rounds);
  const attempts = (out.conflicts ?? 0) + 1;
  const perAttempt = Math.max(1, Math.round(rounds.length / attempts));
  const loadedOnce = rounds.length > 0 || out.outcome?.kind === 'ok' || out.outcome?.kind === 'error';
  if (!loadedOnce || out.outcome?.kind === 'refused') return { statements, transaction: { isolation, wraps } };
  const queryLoads = list(d.loads).map((q) => ({ q, text: queryText(q), l: lowerQuery(model, schema, q, { dialect, ctx, inputs }), rows: queryRows(q) }));

  for (let a = 0; a < attempts; a++) {
    const last = a === attempts - 1;
    const level = dialect === 'sqlite' ? ` (serializable, ${command || locking ? 'immediate: it writes or locks' : 'deferred: it only reads'})` : isolation ? ` (${isolation})` : ' (read-committed, the default)';
    if (wraps) push({ phase: 'begin', operation: `begin the transaction${level}`, kind: 'begin', l: lowerControl({ kind: 'begin', isolation, writes: command || locking }, dialect), rows: [], attempt: a + 1 });
    const mine = rounds.slice(a * perAttempt, last ? rounds.length : (a + 1) * perAttempt);
    const seen = new Set();
    mine.forEach((round, k) => {
      if (k === 0) for (const ql of queryLoads) push({ phase: 'load', operation: `query ${ql.text}`, kind: 'select', l: ql.l, rows: ql.rows, records: ql.l.sources.map((x) => x.record), lock: ql.q.lock ?? null, attempt: a + 1 });
      for (const n of list(round.needs)) {
        const key = JSON.stringify(n);
        if (seen.has(key)) continue;
        seen.add(key);
        const t = tableOf(n.record);
        const want = plainOfCell(n.value);
        const rows = list(round.loaded).filter((r) => r.record === n.record && plainOfCore(t.columns.find((/** @type {any} */ x) => x.field === n.field), new Map(r.values).get(n.field)) === want).map(storedLabel);
        push({ phase: 'load', operation: `need ${n.record}.${n.field} = ${cellText(n.value)}${k > 0 ? ` (round ${k + 1})` : ''}`, kind: 'select', l: lowerNeed(schema, n, { dialect, ctx }), rows, records: [n.record], lock: null, attempt: a + 1 });
      }
    });
    const writes = list((last ? (out.committed ?? out.proposed) : out.proposed)?.writes);
    for (const w of writes) push({ phase: 'commit', operation: writeOperation(w), kind: w.op, l: lowerWrite(schema, w, tenant, dialect), rows: [writeRow(w)], write: true, attempt: a + 1 });
    if (!wraps) continue;
    const ok = last && out.outcome?.kind === 'ok';
    const end = ok ? 'commit' : 'rollback';
    const why = ok ? 'commit the transaction' : !last ? `roll back: the commit conflicted (attempt ${a + 1} of ${attempts})` : out.commitError ? `roll back: the commit is refused (${out.commitError})` : `roll back: the request ends with an error`;
    push({ phase: 'end', operation: why, kind: end, l: lowerControl({ kind: end }, dialect), rows: [], attempt: a + 1 });
  }
  return { statements, transaction: { isolation, wraps } };
}
