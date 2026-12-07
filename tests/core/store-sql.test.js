import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { depot, runDifferential, FIXTURE } from '../../tools/store-sql-differential.js';
import { goldens, GOLDENS } from '../../tools/store-sql-goldens.js';
import { simulateRequest } from '../../src/core/request-sim.js';
import { storeSchema, lowerQuery, lowerWrite, SqlError } from '../../src/core/store-sql.js';
import { parseSqliteTrace, parsePgLog, compareCapture, predictedOf } from '../../src/core/sql-capture.js';

// The SQL of store operations (docs/store-sql.md) on the depot example: the goldens per construct and dialect, the
// differential on the real SQLite built into Node, simulate with a backend and the database model reacting, and the
// capture check on captures from real runs (tests/fixtures/store-sql/capture, made by tools/sql-capture.js run on
// node:sqlite, on a PostgreSQL server, and through the sqlite3 shell .trace).

const { model, cases } = depot();
const CAP = path.join(FIXTURE, 'capture');
const read = (/** @type {string} */ f) => fs.readFileSync(path.join(CAP, f), 'utf8');
const predicted = (/** @type {string} */ backend) => predictedOf([`${backend}-reserve.json`, `${backend}-cancel.json`].map((f) => JSON.parse(read(f))));
/** @param {string} contract @param {string} as @param {any} input @param {any} opts */
const sim = (contract, as, input, opts) => simulateRequest(model, { contract, as, tenant: 't-a', input, state: 'opening' }, opts);

// @evidence store-sql-lowered
test('every construct lowers to the golden SQL of both dialects', () => {
  const was = JSON.parse(fs.readFileSync(GOLDENS, 'utf8'));
  const now = goldens();
  assert.deepEqual(Object.keys(now).sort(), Object.keys(was).sort());
  for (const k of Object.keys(now)) assert.deepEqual(now[k], was[k], k);
});

// @evidence store-sql-lowered
test('a lowered statement binds every value as a parameter and writes only term literals inline', () => {
  const schema = storeSchema(model);
  const q = lowerQuery(model, schema, cases.queries.find((/** @type {any} */ x) => x.name === 'row-policy').term, { dialect: 'postgres', ctx: { tenant: 't-a', principal: 'ann', tenantScoped: true, rowAccess: [] }, output: true });
  assert.match(q.sql, /r\.tenant = \$1 AND r\.holder = \$2/);
  assert.deepEqual(q.params.map((p) => p.value), ['t-a', 'ann']);
  const w = lowerWrite(schema, { op: 'update', record: 'stock', key: [['sku', { Text: "it's" }]], set: [['available', { Int: 1 }]], version: 2 }, 't-a', 'sqlite');
  assert.equal(w.sql, 'UPDATE stock SET available = ?, version = version + 1 WHERE tenant = ? AND sku = ? AND version = ?');
  assert.deepEqual(w.params.map((p) => p.value), [1, 't-a', "it's", 2]);
});

// @evidence store-sql-lowered
test('a write to a record with no table is refused', () => {
  const schema = storeSchema(model);
  assert.throws(() => lowerWrite(schema, { op: 'delete', record: 'nothing', key: [] }, 't-a', 'sqlite'), SqlError);
});

// @evidence store-sql-differential
test('the lowered SQL gives on node sqlite the rows and tables the Lean evaluation gives', async () => {
  const { checks } = await runDifferential({ engines: ['sqlite'] });
  assert.ok(checks.length >= cases.queries.length + 2 * cases.requests.length);
  assert.deepEqual(checks.filter((c) => !c.ok).map((c) => `${c.kind} ${c.name}: ${JSON.stringify(c.detail)}`), []);
});

// @evidence store-sql-simulate
test('simulate with a backend lists each statement with its SQL and parameters and the model reaction', () => {
  const r = sim('reserve', 'ann', { id: 'r-3', sku: 's-1', holder: 'ann', quantity: 2 }, { backend: 'postgres' });
  const q = r.sql.requests[0];
  assert.equal(r.sql.backend, 'postgres');
  assert.deepEqual(q.statements.map((/** @type {any} */ s) => s.phase), ['begin', 'load', 'load', 'commit', 'commit', 'commit', 'end']);
  assert.equal(q.statements[0].sql, 'BEGIN ISOLATION LEVEL REPEATABLE READ');
  assert.match(q.statements[1].sql, /FOR UPDATE$/);
  assert.equal(q.statements[1].paramsText, "$1 = 't-a', $2 = 's-1', $3 = 't-a'");
  const reactions = r.sql.model.reactions.map((/** @type {any} */ x) => x.reaction.join(' / '));
  assert.match(reactions[0], /repeatable read/);
  assert.match(reactions[1], /snapshot/);
  assert.match(reactions.at(-1), /committed/);
});

// @evidence store-sql-simulate
test('two concurrent requests on postgres show the lock wait and the serialization failure', () => {
  const r = sim('reserve', 'ann', { id: 'r-3', sku: 's-1', holder: 'ann', quantity: 2 }, { backend: 'postgres', concurrent: { contract: 'reserve', as: 'ben', tenant: 't-a', state: 'opening', input: { id: 'r-4', sku: 's-1', holder: 'ben', quantity: 1 } } });
  const text = r.sql.model.reactions.filter((/** @type {any} */ x) => x.request === 2).flatMap((/** @type {any} */ x) => x.reaction).join('\n');
  assert.match(text, /waits/);
  assert.match(text, /40001/);
});

// @evidence store-sql-simulate
test('two concurrent requests on sqlite wait for the write lock and go on after the first commit', () => {
  const r = sim('reserve', 'ann', { id: 'r-3', sku: 's-1', holder: 'ann', quantity: 2 }, { backend: 'sqlite', concurrent: { contract: 'reserve', as: 'ben', tenant: 't-a', state: 'opening', input: { id: 'r-4', sku: 's-1', holder: 'ben', quantity: 1 } } });
  const second = r.sql.model.reactions.filter((/** @type {any} */ x) => x.request === 2);
  assert.match(second[0].reaction.join('\n'), /waits for the write lock[\s\S]*COMMIT[\s\S]*gets the database write lock/);
  assert.match(second.at(-1).reaction.join('\n'), /committed/);
});

// @evidence store-sql-capture
test('captures from real sqlite and postgres runs are what the specification predicts', () => {
  for (const [backend, text, parse] of /** @type {const} */ ([['sqlite', read('sqlite.trace'), parseSqliteTrace], ['sqlite', read('sqlite-shell.trace'), parseSqliteTrace], ['postgres', read('postgres.log'), parsePgLog]])) {
    const p = predicted(backend);
    const report = compareCapture(parse(text), p.statements, { dialect: p.dialect });
    assert.equal(report.ok, true, JSON.stringify(report));
    assert.equal(report.matched, p.statements.length);
  }
});

// @evidence store-sql-capture
test('a sqlite trace with a changed value and a statement too many and one too few is refused', () => {
  const p = predicted('sqlite');
  const r = compareCapture(parseSqliteTrace(read('sqlite-bad.trace')), p.statements, { dialect: 'sqlite' });
  assert.equal(r.ok, false);
  assert.deepEqual(r.unpredicted.map((u) => u.text.split(' ')[0]), ['UPDATE', 'SELECT']);
  assert.deepEqual(r.unpredicted[0].near, { request: 1, n: 4, why: 'the same statement with other values' });
  assert.deepEqual(r.unseen.map((u) => `${u.request}.${u.n}`), ['1.4', '2.4']);
});

// @evidence store-sql-capture
test('a postgres log with a session setting and a changed parameter and a missing read is refused', () => {
  const p = predicted('postgres');
  const r = compareCapture(parsePgLog(read('postgres-bad.log')), p.statements, { dialect: 'postgres' });
  assert.equal(r.ok, false);
  assert.deepEqual(r.unpredicted.map((u) => u.text.split(' ')[0]), ['SET', 'INSERT']);
  assert.deepEqual(r.unseen.map((u) => `${u.request}.${u.n}`), ['1.5', '2.2']);
  const ignoring = compareCapture(parsePgLog(read('postgres-bad.log')), p.statements, { dialect: 'postgres', ignore: [/^SET search_path/i] });
  assert.deepEqual(ignoring.ignored.map((x) => x.text), ['SET search_path TO public']);
  assert.equal(ignoring.unpredicted.length, 1);
});
