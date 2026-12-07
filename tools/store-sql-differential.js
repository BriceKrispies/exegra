#!/usr/bin/env node
// The differential check of docs/store-sql.md: the SQL Exegra lowers runs on real engines and gives what Exegra's
// own evaluation gives.
//
//   node tools/store-sql-differential.js [--engine sqlite|postgres|all] [--pg-url URL] [--json]
//
// On the depot example (tests/fixtures/store-sql/depot, world state opening) and its cases
// (tests/fixtures/store-sql/cases.json):
//   - each query term with output is lowered, run on a scratch database seeded with the world state, and its rows
//     are compared with the Lean evaluation (req.query, as simulate --query runs it): as a multiset, and in order
//     when the case's order is total;
//   - each request runs on the Lean request step, and its statements (src/core/request-sql.js) run on a fresh
//     scratch database: the rows its reads return are compared with the rows the step loaded, and the tables after
//     its last statement with the store the step left.
// The exit status is 1 when anything differs. PostgreSQL defaults to the local server of
// tools/store-sql-engines.js (EXEGRA_FIDELITY_PG_URL overrides it).

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { analyzeImports, setLibraryReader } from '../src/core/libraries.js';
import { readLibraryFile } from './workspace.js';
import { simulateQuery, simulationInput } from '../src/core/request-sim.js';
import { requestStatements } from '../src/core/request-sql.js';
import { storeSchema, lowerQuery } from '../src/core/store-sql.js';
import { initLean, call as leanCall } from '../src/core/lean.js';
import { openEngine, seed, dumpTables, storeLines, canon } from './store-sql-engines.js';

const HERE = path.dirname(fileURLToPath(import.meta.url));
export const FIXTURE = path.join(HERE, '..', 'tests', 'fixtures', 'store-sql');

/** The depot example's model and cases. */
export function depot() {
  setLibraryReader(readLibraryFile);
  const r = analyzeImports(fs.readFileSync(path.join(FIXTURE, 'depot', 'spec.jsonc'), 'utf8'));
  if (!r.model) throw new Error('the depot example does not analyse');
  const cases = JSON.parse(fs.readFileSync(path.join(FIXTURE, 'cases.json'), 'utf8'));
  return { model: r.model, cases };
}

/** The world state's store, as the step holds it. @param {any} model @param {string} state */
function worldStore(model, state) {
  const any = (model.byKind.contract ?? []).find((/** @type {any} */ c) => c.data.realisation === 'derived');
  return simulationInput(model, { contract: any.id, state }).input.store;
}

/** The kinds of a term's output columns. @param {any} schema @param {any[]} sources @param {any[]} columns */
function outputKinds(schema, sources, columns, term) {
  return columns.map((c) => {
    if (c.field) return schema.tables.get(sources[c.source].record).columns.find((/** @type {any} */ x) => x.field === c.field).kind;
    const a = String(term.aggregates[c.name]);
    if (a === 'count' || a.startsWith('sum')) return 'num';
    const [alias, field] = a.split(' ')[1].split('.');
    const src = sources.find((/** @type {any} */ s) => s.alias === alias);
    return schema.tables.get(src.record).columns.find((/** @type {any} */ x) => x.field === field).kind;
  });
}

const key = (/** @type {any[]} */ row) => JSON.stringify(row);
/** Rows equal as multisets. @param {any[][]} a @param {any[][]} b */
const sameBag = (a, b) => JSON.stringify(a.map(key).sort()) === JSON.stringify(b.map(key).sort());

/**
 * Run the differential check on the engines named.
 * @param {{engines: ('sqlite'|'postgres')[], pgUrl?: string, log?: (s: string) => void}} opts
 * @returns {Promise<{checks: {engine: string, kind: string, name: string, ok: boolean, detail?: any}[]}>}
 */
export async function runDifferential(opts) {
  const { model, cases } = depot();
  initLean();
  const schema = storeSchema(model);
  const store = worldStore(model, cases.state);
  /** @type {{engine: string, kind: string, name: string, ok: boolean, detail?: any}[]} */
  const checks = [];
  for (const dialect of opts.engines) {
    const e = await openEngine(dialect, opts.pgUrl);
    try {
      await seed(e, schema, store);
      for (const q of cases.queries) {
        const lean = simulateQuery(model, { query: q.term, state: cases.state, as: q.as, tenant: q.tenant, contract: q.contract });
        const ctx = { tenant: q.tenant ?? null, principal: q.as ?? null, tenantScoped: q.tenant !== undefined, rowAccess: [] };
        const l = lowerQuery(model, schema, q.term, { dialect, ctx, output: true });
        const kinds = outputKinds(schema, l.sources, l.columns, q.term);
        const sqlRows = (await e.run(l)).rows.map((row) => row.map((v, i) => canon(v, kinds[i])));
        const leanRows = lean.rows.map((/** @type {any} */ row) => l.columns.map((c, i) => canon(row[c.name], kinds[i])));
        const ok = q.ordered ? key(sqlRows) === key(leanRows) : sameBag(sqlRows, leanRows);
        checks.push({ engine: dialect, kind: 'query', name: q.name, ok, ...(ok ? {} : { detail: { sql: l.sql, sqlRows, leanRows } }) });
      }
    } finally { await e.close(); }

    for (const rq of cases.requests) {
      const spec = { contract: rq.contract, as: rq.as, tenant: rq.tenant, input: rq.input, state: cases.state };
      const sim = simulationInput(model, spec);
      const r = leanCall('req.run', sim.input);
      if (!r.ok) throw new Error(/** @type {any} */ (r).error);
      const out = /** @type {any} */ (r).value;
      const { statements } = requestStatements(model, sim, out, rq.input, dialect);
      const e2 = await openEngine(dialect, opts.pgUrl);
      try {
        await seed(e2, schema, store);
        // The rows each read returns, cut per source into the step's rows (record[tenant] and the fields).
        /** @type {Set<string>} */
        const read = new Set();
        for (const st of statements) {
          const res = await e2.run(st);
          if (st.kind !== 'select') continue;
          for (const row of res.rows) {
            let off = 0;
            for (const rec of st.records ?? []) {
              const t = /** @type {any} */ (schema.tables.get(rec));
              const vals = row.slice(off, off + t.columns.length);
              off += t.columns.length;
              read.add(`${t.record}[${t.tenant ? sim.input.request.tenant : ''}] ${t.columns.map((/** @type {any} */ c, i) => `${c.field}=${JSON.stringify(canon(vals[i], c.kind))}`).join(' ')}`);
            }
          }
        }
        const loaded = new Set(out.rounds.flatMap((/** @type {any} */ round) => storeLines(schema, round.loaded)));
        const okRead = key([...loaded].sort()) === key([...read].sort());
        const after = await dumpTables(e2, schema);
        const okStore = key(after) === key(storeLines(schema, out.store));
        checks.push({ engine: dialect, kind: 'request-reads', name: rq.name, ok: okRead, ...(okRead ? {} : { detail: { lean: [...loaded].sort(), sql: [...read].sort() } }) });
        checks.push({ engine: dialect, kind: 'request-store', name: rq.name, ok: okStore, ...(okStore ? {} : { detail: { lean: storeLines(schema, out.store), sql: after } }) });
      } finally { await e2.close(); }
    }
  }
  return { checks };
}

async function main() {
  const { values } = parseArgs({ options: { engine: { type: 'string', default: 'all' }, 'pg-url': { type: 'string' }, json: { type: 'boolean' } } });
  const engines = /** @type {('sqlite'|'postgres')[]} */ (values.engine === 'all' ? ['sqlite', 'postgres'] : [values.engine]);
  const killer = setTimeout(() => { console.error('store-sql-differential: stopped after 120 s'); process.exit(1); }, 120000);
  killer.unref();
  const { checks } = await runDifferential({ engines, pgUrl: values['pg-url'] });
  if (values.json) console.log(JSON.stringify({ checks }, null, 2));
  else for (const c of checks) console.log(`${c.ok ? 'ok  ' : 'FAIL'} ${c.engine} ${c.kind} ${c.name}${c.ok ? '' : `\n${JSON.stringify(c.detail, null, 2)}`}`);
  const failed = checks.filter((c) => !c.ok).length;
  console.log(`${checks.length - failed} of ${checks.length} agree`);
  process.exit(failed ? 1 : 0);
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main().catch((e) => { console.error(e); process.exit(1); });
