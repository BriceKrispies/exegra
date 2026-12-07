#!/usr/bin/env node
// The capture check of docs/store-sql.md, and a run that produces a capture on the real engines.
//
//   node tools/sql-capture.js check --predicted sim.json [--predicted sim2.json ...] --capture FILE
//        [--format sqlite-trace|pg-log] [--ignore REGEX ...] [--json]
//     Compare SQL captured from a real run (a SQLite trace, a PostgreSQL log with log_statement = 'all') with what
//     the specification predicts: the results of `exegra simulate --backend ... --json`, one file per request, in the
//     order the requests ran. Reports every captured statement the specification does not predict and every
//     predicted statement the capture does not hold; exit 1 when there is either.
//
//   node tools/sql-capture.js run --predicted sim.json [...] --specs DIR --project P --state S --out FILE
//        [--pg-url URL]
//     Run the predicted statements on a scratch database of their backend (node:sqlite, or PostgreSQL at --pg-url),
//     created from the project's records and seeded with the world state, capturing what the engine reports of each
//     statement (tools/store-sql-engines.js), and write the capture to FILE. Each request runs on the same
//     connection, one after the other.

import fs from 'node:fs';
import { parseArgs } from 'node:util';
import { createWorkspace, readLibraryFile } from './workspace.js';
import { Project } from '../src/core/project.js';
import { setLibraryReader } from '../src/core/libraries.js';
import { simulationInput } from '../src/core/request-sim.js';
import { storeSchema } from '../src/core/store-sql.js';
import { parsePgLog, parseSqliteTrace, compareCapture, predictedOf } from '../src/core/sql-capture.js';
import { openEngine, seed } from './store-sql-engines.js';

/** A predicted value (JSON) with the kind a driver binds it as. @param {any} v */
const asParam = (v) => ({ value: v, kind: typeof v === 'boolean' ? 'bool' : typeof v === 'number' ? (Number.isInteger(v) ? 'int' : 'num') : 'text' });

/** The simulate results named by --predicted. @param {string[]} files */
const readPredicted = (files) => predictedOf(files.map((f) => JSON.parse(fs.readFileSync(f, 'utf8'))));

/** @param {any} report */
function printReport(report) {
  console.log(`${report.dialect}: ${report.captured} captured, ${report.predicted} predicted, ${report.matched} matched${report.valuesUnchecked ? ` (${report.valuesUnchecked} by text only: the trace shows no values)` : ''}${report.ignored.length ? `, ${report.ignored.length} ignored` : ''}`);
  for (const u of report.unpredicted) console.log(`unpredicted (capture line ${u.line}${u.session ? `, session ${u.session}` : ''}): ${u.text}${u.params ? `  [${u.params.map((/** @type {any} */ x) => (x === null ? 'NULL' : `'${x}'`)).join(', ')}]` : ''}${u.near ? `\n  ${u.near.why} as predicted statement ${u.near.request}.${u.near.n}` : ''}`);
  for (const u of report.unseen) console.log(`not seen (request ${u.request}, statement ${u.n}${u.operation ? `: ${u.operation}` : ''}): ${u.sql}${u.params.length ? `  [${u.params.map((/** @type {any} */ x) => JSON.stringify(x)).join(', ')}]` : ''}`);
  console.log(report.ok ? 'the capture is what the specification predicts' : 'the capture and the specification differ');
}

async function main() {
  const [cmd, ...rest] = process.argv.slice(2);
  const { values } = parseArgs({
    args: rest,
    options: {
      predicted: { type: 'string', multiple: true }, capture: { type: 'string' }, format: { type: 'string' }, ignore: { type: 'string', multiple: true },
      json: { type: 'boolean' }, specs: { type: 'string' }, project: { type: 'string' }, state: { type: 'string' }, out: { type: 'string' }, 'pg-url': { type: 'string' },
    },
  });
  if (!values.predicted?.length) { console.error('--predicted: the JSON result of exegra simulate --backend, at least one'); process.exit(2); }
  const { dialect, statements } = readPredicted(values.predicted);

  if (cmd === 'check') {
    if (!values.capture) { console.error('check needs --capture FILE'); process.exit(2); }
    const format = values.format ?? (dialect === 'postgres' ? 'pg-log' : 'sqlite-trace');
    const text = fs.readFileSync(values.capture, 'utf8');
    const captured = format === 'pg-log' ? parsePgLog(text) : parseSqliteTrace(text);
    const report = compareCapture(captured, statements, { dialect, ignore: (values.ignore ?? []).map((r) => new RegExp(r, 'i')) });
    if (values.json) console.log(JSON.stringify(report, null, 2)); else printReport(report);
    process.exit(report.ok ? 0 : 1);
  }
  if (cmd === 'run') {
    if (!values.specs || !values.project || !values.state || !values.out) { console.error('run needs --specs, --project, --state and --out'); process.exit(2); }
    setLibraryReader(readLibraryFile);
    const data = await createWorkspace(values.specs).read(values.project);
    const model = new Project({ name: values.project, specText: data.spec.text }).model;
    if (!model) { console.error(`project ${values.project} does not analyse`); process.exit(2); }
    const any = (model.byKind.contract ?? []).find((c) => c.data.realisation === 'derived');
    const store = simulationInput(model, { contract: /** @type {any} */ (any).id, state: values.state }).input.store;
    const schema = storeSchema(model);
    const e = await openEngine(dialect, values['pg-url']);
    const killer = setTimeout(() => { console.error('sql-capture run: stopped after 60 s'); process.exit(1); }, 60000);
    killer.unref();
    try {
      await seed(e, schema, store);
      await e.startCapture();
      for (const s of statements) {
        await e.run({ sql: s.sql, params: /** @type {any} */ (s.params.map(asParam)) });
      }
    } finally {
      fs.writeFileSync(values.out, e.capture());
      await e.close();
    }
    console.log(`ran ${statements.length} statements on ${dialect}; the capture is in ${values.out}`);
    return;
  }
  console.error('usage: sql-capture.js check|run --predicted FILE ... (see the head of the file)');
  process.exit(2);
}

main().catch((e) => { console.error(e); process.exit(1); });
