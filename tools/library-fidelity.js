#!/usr/bin/env node
// Fidelity of the model libraries against the real engines (WG-6420, docs/model-libraries.md).
//
//   node tools/library-fidelity.js [--engine sqlite|postgres|all] [--record] [--pg-url <url>] [--json]
//
// With --record, the scenarios below run on real SQLite (node:sqlite, the SQLite built into Node) and on a real
// PostgreSQL server (--pg-url, default the local container of the Strata repository; a scratch database is
// created and dropped), and each run is written as a recorded trace, libraries/<library>/fidelity/<name>.jsonl:
// JSON Lines rows {seq, event, payload}, in the order the harness observed them (untimed: the order is the
// clock). The events are the library's own: what a client sent, and what the engine answered.
//
// Then, with or without --record, every trace in those directories is replayed through the library's engine
// machines (replayRecordedTrace of src/core/replay.js, the replay `exegra replay` and the `replays` claims use),
// read from the library's check specification (libraries/<library>/spec.jsonc, which imports the library), and
// must replay without a divergence. Each deliberately wrong model variant the check specification declares
// (behaviours named <library>-check-wrong-*) must diverge on the traces listed for it. The report says which
// traces replayed, which variants were rejected and why; the exit status is 1 when an expectation fails.
//
// Timers are recorded as the engine shows them: the busy timeout of a SQLite connection and the lock_timeout of a
// PostgreSQL session appear as their own event (sqlite__busy-timeout, postgres__lock-timer) just before the error
// they caused, since nothing else observes them.
//
// Long-running pieces have their own limits: each PostgreSQL step waits at most a few seconds, the crashing SQLite
// child process is killed, and the whole run stops after 120 s (EXEGRA_FIDELITY_TIMEOUT_S).

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { Worker } from 'node:worker_threads';
import { parseArgs } from 'node:util';
import { createWorkspace, readLibraryFile } from './workspace.js';
import { connect, parsePgUrl, PgError } from './pg-wire.js';
import { Project } from '../src/core/project.js';
import { setLibraryReader } from '../src/core/libraries.js';
import { parseRecordedTrace, traceDigest } from '../src/core/recorded-trace.js';
import { replayRecordedTrace } from '../src/core/replay.js';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const REPO = path.resolve(HERE, '..');
const LIBRARIES = path.join(REPO, 'libraries');
const DEFAULT_PG_URL = 'postgres://strata:strata@127.0.0.1:55432/strata?sslmode=disable';

const sleep = (/** @type {number} */ ms) => new Promise((r) => setTimeout(r, ms));

/** The rows of one recorded run. */
class Recorder {
  constructor() { /** @type {{seq: number, event: string, payload?: Record<string, any>}[]} */ this.rows = []; /** @type {Record<string, any>} */ this.observed = {}; }
  /** @param {string} event @param {Record<string, any>} [payload] */
  add(event, payload) { this.rows.push({ seq: this.rows.length, event, ...(payload && Object.keys(payload).length ? { payload } : {}) }); }
  text() { return this.rows.map((r) => JSON.stringify(r)).join('\n') + '\n'; }
}

/** A step that must finish within `ms`, or the run fails with `what`. @template T @param {Promise<T>} p @param {number} ms @param {string} what @returns {Promise<T>} */
function within(p, ms, what) {
  return Promise.race([p, new Promise((_, rej) => setTimeout(() => rej(new Error(`${what} did not finish within ${ms} ms`)), ms))]);
}

// ---------------------------------------------------------------------------------------------------------------
// SQLite
// ---------------------------------------------------------------------------------------------------------------

/** @returns {Promise<typeof import('node:sqlite')>} */
const sqlite = () => import('node:sqlite');
const SQLITE_BUSY = 5;
const SQLITE_BUSY_SNAPSHOT = 517;

/** A fresh scratch directory for one SQLite run. */
function scratch(name) {
  return fs.mkdtempSync(path.join(os.tmpdir(), `exegra-fidelity-${name}-`));
}

/** @param {any} DatabaseSync @param {string} file @param {number} busyMs */
function openWal(DatabaseSync, file, busyMs) {
  const db = new DatabaseSync(file);
  db.exec(`PRAGMA journal_mode=WAL; PRAGMA busy_timeout=${busyMs};`);
  return db;
}

/** @type {Record<string, {library: string, behaviors: string[], record: (rec: Recorder, ctx: any) => Promise<void>, note: string}>} */
const TRACES = {
  'sqlite-lock-busy': {
    library: 'sqlite', behaviors: ['sqlite__writer-lock'],
    note: 'B begins a write while A holds the lock; B\'s busy timeout (200 ms) expires before A commits.',
    async record(rec) {
      const { DatabaseSync } = await sqlite();
      const file = path.join(scratch('lock'), 'db.sqlite');
      const a = openWal(DatabaseSync, file, 200);
      a.exec('CREATE TABLE t(x)');
      const b = openWal(DatabaseSync, file, 200);
      rec.add('sqlite__begin-write', { conn: 'a' }); a.exec('BEGIN IMMEDIATE'); rec.add('sqlite__write-granted', { conn: 'a' });
      a.exec('INSERT INTO t VALUES (1)');
      rec.add('sqlite__begin-write', { conn: 'b' });
      const t0 = performance.now();
      try { b.exec('BEGIN IMMEDIATE'); rec.add('sqlite__write-granted', { conn: 'b' }); } catch (e) {
        if (/** @type {any} */ (e).errcode !== SQLITE_BUSY) throw e;
        rec.observed.busyAfterMs = Math.round(performance.now() - t0);
        rec.add('sqlite__busy-timeout', { conn: 'b' }); rec.add('sqlite__busy', { conn: 'b' });
      }
      rec.add('sqlite__commit', { conn: 'a' }); a.exec('COMMIT'); rec.add('sqlite__committed', { conn: 'a' });
      a.close(); b.close();
    },
  },
  'sqlite-lock-wait': {
    library: 'sqlite', behaviors: ['sqlite__writer-lock'],
    note: 'B (in a worker thread, busy timeout 5 s) begins a write while A holds the lock; A commits 300 ms later and B gets the lock.',
    async record(rec) {
      const { DatabaseSync } = await sqlite();
      const file = path.join(scratch('wait'), 'db.sqlite');
      const a = openWal(DatabaseSync, file, 5000);
      a.exec('CREATE TABLE t(x)');
      const worker = new Worker(`
        const { parentPort, workerData } = require('node:worker_threads');
        const { DatabaseSync } = require('node:sqlite');
        const db = new DatabaseSync(workerData.file);
        db.exec('PRAGMA busy_timeout=5000');
        parentPort.on('message', (m) => {
          if (m === 'begin') { const t0 = Date.now(); parentPort.postMessage({ starting: true }); try { db.exec('BEGIN IMMEDIATE'); parentPort.postMessage({ granted: true, waitedMs: Date.now() - t0 }); } catch (e) { parentPort.postMessage({ error: e.errcode }); } }
          if (m === 'commit') { db.exec('INSERT INTO t VALUES (2)'); db.exec('COMMIT'); parentPort.postMessage({ committed: true }); db.close(); }
        });`, { eval: true, workerData: { file } });
      /** @type {any[]} */
      const inbox = [];
      /** @type {((m: any) => void)|null} */
      let wake = null;
      worker.on('message', (m) => { inbox.push(m); if (wake) { const w = wake; wake = null; w(m); } });
      const next = () => (inbox.length ? Promise.resolve(inbox.shift()) : new Promise((r) => { wake = () => r(inbox.shift()); }));
      rec.add('sqlite__begin-write', { conn: 'a' }); a.exec('BEGIN IMMEDIATE'); rec.add('sqlite__write-granted', { conn: 'a' });
      a.exec('INSERT INTO t VALUES (1)');
      rec.add('sqlite__begin-write', { conn: 'b' });
      worker.postMessage('begin');
      await within(next(), 5000, 'the worker starting its write'); // {starting}
      await sleep(300);
      rec.add('sqlite__commit', { conn: 'a' }); a.exec('COMMIT'); rec.add('sqlite__committed', { conn: 'a' });
      const g = await within(next(), 5000, 'the worker getting the lock');
      if (!g.granted) throw new Error(`the worker did not get the lock: ${JSON.stringify(g)}`);
      rec.observed.waitedMs = g.waitedMs;
      rec.add('sqlite__write-granted', { conn: 'b' });
      rec.add('sqlite__commit', { conn: 'b' }); worker.postMessage('commit');
      await within(next(), 5000, 'the worker committing');
      rec.add('sqlite__committed', { conn: 'b' });
      await worker.terminate();
      a.close();
    },
  },
  'sqlite-snapshot-checkpoint': {
    library: 'sqlite', behaviors: ['sqlite__wal'],
    note: 'A read transaction across commits; a PASSIVE checkpoint while it is open, and one after it ends.',
    async record(rec) {
      const { DatabaseSync } = await sqlite();
      const file = path.join(scratch('wal'), 'db.sqlite');
      const w = openWal(DatabaseSync, file, 1000);
      w.exec('PRAGMA wal_autocheckpoint=0; CREATE TABLE t(x); PRAGMA wal_checkpoint(TRUNCATE);');
      const r = openWal(DatabaseSync, file, 1000);
      const count = (/** @type {any} */ db) => db.prepare('SELECT count(*) AS n FROM t').get().n;
      const commit = () => { rec.add('sqlite__commit-txn', { conn: 'w' }); w.exec('INSERT INTO t VALUES (1)'); rec.add('sqlite__txn-committed', { rows: count(w) }); };
      const checkpoint = () => {
        rec.add('sqlite__checkpoint');
        const c = w.prepare('PRAGMA wal_checkpoint(PASSIVE)').get();
        rec.observed.checkpoints = [...(rec.observed.checkpoints ?? []), c];
        rec.add('sqlite__checkpoint-result', { complete: c.busy === 0 && c.log === c.checkpointed });
      };
      commit(); commit();
      rec.add('sqlite__read-begin'); r.exec('BEGIN'); rec.add('sqlite__read-result', { rows: count(r) });
      commit();
      checkpoint();
      rec.add('sqlite__read'); rec.add('sqlite__read-result', { rows: count(r) });
      commit();
      rec.add('sqlite__read-end'); r.exec('COMMIT');
      checkpoint();
      rec.add('sqlite__read'); rec.add('sqlite__read-result', { rows: count(r) });
      w.close(); r.close();
    },
  },
  'sqlite-busy-snapshot': {
    library: 'sqlite', behaviors: ['sqlite__wal'],
    note: 'A read transaction whose snapshot is stale tries to write: SQLITE_BUSY_SNAPSHOT at once, though its busy timeout is 2 s.',
    async record(rec) {
      const { DatabaseSync } = await sqlite();
      const file = path.join(scratch('snap'), 'db.sqlite');
      const w = openWal(DatabaseSync, file, 2000);
      w.exec('CREATE TABLE t(x)');
      const r = openWal(DatabaseSync, file, 2000);
      const count = (/** @type {any} */ db) => db.prepare('SELECT count(*) AS n FROM t').get().n;
      rec.add('sqlite__commit-txn', { conn: 'w' }); w.exec('INSERT INTO t VALUES (1)'); rec.add('sqlite__txn-committed', { rows: count(w) });
      rec.add('sqlite__read-begin'); r.exec('BEGIN'); rec.add('sqlite__read-result', { rows: count(r) });
      rec.add('sqlite__commit-txn', { conn: 'w' }); w.exec('INSERT INTO t VALUES (2)'); rec.add('sqlite__txn-committed', { rows: count(w) });
      rec.add('sqlite__write-in-read');
      const t0 = performance.now();
      try { r.exec('INSERT INTO t VALUES (3)'); throw new Error('the write in a stale read transaction succeeded'); } catch (e) {
        const code = /** @type {any} */ (e).errcode;
        if (code !== SQLITE_BUSY_SNAPSHOT && code !== SQLITE_BUSY) throw e;
        rec.observed.errcode = code;
        rec.observed.failedAfterMs = Math.round(performance.now() - t0);
        rec.add('sqlite__busy-snapshot');
      }
      rec.add('sqlite__read-end'); r.exec('ROLLBACK');
      w.close(); r.close();
    },
  },
  'sqlite-process-crash': {
    library: 'sqlite', behaviors: ['sqlite__wal'],
    note: 'A child process commits three rows with synchronous=OFF and is killed; the database is reopened.',
    async record(rec) {
      const { DatabaseSync } = await sqlite();
      const file = path.join(scratch('crash'), 'db.sqlite');
      const init = openWal(DatabaseSync, file, 1000);
      init.exec('CREATE TABLE t(x)');
      init.close();
      const code = `
        const { DatabaseSync } = require('node:sqlite');
        const db = new DatabaseSync(process.argv[1]);
        db.exec('PRAGMA journal_mode=WAL; PRAGMA synchronous=OFF;');
        process.stdin.on('data', (d) => {
          for (const line of String(d).split('\\n').filter(Boolean)) {
            if (line === 'commit') { db.exec('INSERT INTO t VALUES (1)'); process.stdout.write('committed ' + db.prepare('SELECT count(*) AS n FROM t').get().n + '\\n'); }
          }
        });`;
      const child = spawn(process.execPath, ['-e', code, file], { stdio: ['pipe', 'pipe', 'inherit'] });
      let out = '';
      /** @type {(() => void)|null} */
      let onLine = null;
      child.stdout.on('data', (d) => { out += d; if (onLine) onLine(); });
      const nextLine = () => new Promise((res) => {
        const take = () => { const i = out.indexOf('\n'); if (i < 0) return false; const line = out.slice(0, i); out = out.slice(i + 1); onLine = null; res(line); return true; };
        if (!take()) onLine = () => { take(); };
      });
      for (let i = 0; i < 3; i++) {
        rec.add('sqlite__commit-txn', { conn: 'w' });
        child.stdin.write('commit\n');
        const line = /** @type {string} */ (await within(nextLine(), 5000, 'the child committing'));
        rec.add('sqlite__txn-committed', { rows: Number(line.split(' ')[1]) });
      }
      const exited = new Promise((res) => child.on('exit', res));
      rec.add('sqlite__process-crash');
      child.kill('SIGKILL');
      await within(exited, 5000, 'the child dying');
      rec.add('sqlite__reopen');
      const db = openWal(DatabaseSync, file, 1000);
      rec.add('sqlite__reopened', { rows: db.prepare('SELECT count(*) AS n FROM t').get().n });
      db.close();
    },
  },
  'sqlite-backup-restore': {
    library: 'sqlite', behaviors: ['sqlite__backup'],
    note: 'Commits on a primary, shipped with the online backup API after two and after four; the primary is lost after the fifth and the replica restored.',
    async record(rec) {
      const { DatabaseSync, backup } = await sqlite();
      const dir = scratch('backup');
      const primaryFile = path.join(dir, 'primary.sqlite');
      const replicaFile = path.join(dir, 'replica.sqlite');
      const p = openWal(DatabaseSync, primaryFile, 1000);
      p.exec('CREATE TABLE t(x)');
      const count = (/** @type {any} */ db) => db.prepare('SELECT count(*) AS n FROM t').get().n;
      const commit = () => { rec.add('sqlite__b-commit'); p.exec('INSERT INTO t VALUES (1)'); rec.add('sqlite__b-committed', { count: count(p) }); };
      const ship = async () => { rec.add('sqlite__ship'); await backup(p, replicaFile); rec.add('sqlite__shipped', { count: count(p) }); };
      commit(); commit(); await ship();
      commit(); commit(); await ship();
      commit();
      rec.add('sqlite__primary-lost'); p.close(); for (const f of fs.readdirSync(dir)) if (f.startsWith('primary')) fs.rmSync(path.join(dir, f));
      rec.add('sqlite__restore');
      const restoredFile = path.join(dir, 'restored.sqlite');
      fs.copyFileSync(replicaFile, restoredFile);
      const r = new DatabaseSync(restoredFile);
      rec.add('sqlite__restored', { count: count(r) });
      r.close();
    },
  },

  // -------------------------------------------------------------------------------------------------------------
  // PostgreSQL
  // -------------------------------------------------------------------------------------------------------------
  'postgres-visibility-rr': {
    library: 'postgres', behaviors: ['postgres__mvcc'],
    note: 't1 (REPEATABLE READ) reads a, t2 (READ COMMITTED) sets a = 5 and commits, t1 reads a again.',
    async record(rec, ctx) { await visibility(rec, ctx, 'rr', true); },
  },
  'postgres-snapshot-at-first-read': {
    library: 'postgres', behaviors: ['postgres__mvcc'],
    note: 't1 begins REPEATABLE READ, then t2 sets a = 5 and commits, then t1 reads a for the first time: its snapshot is taken by that read, not by BEGIN.',
    async record(rec, ctx) { await visibility(rec, ctx, 'rr', false); },
  },
  'postgres-visibility-rc': {
    library: 'postgres', behaviors: ['postgres__mvcc'],
    note: 't1 (READ COMMITTED) reads a, t2 sets a = 5 and commits, t1 reads a again.',
    async record(rec, ctx) { await visibility(rec, ctx, 'rc', true); },
  },
  'postgres-write-skew-ser': {
    library: 'postgres', behaviors: ['postgres__mvcc'],
    note: 'Two SERIALIZABLE transactions each read a and b and set one of them to 0.',
    async record(rec, ctx) { await writeSkew(rec, ctx, 'ser'); },
  },
  'postgres-write-skew-rc': {
    library: 'postgres', behaviors: ['postgres__mvcc'],
    note: 'Two READ COMMITTED transactions each read a and b and set one of them to 0.',
    async record(rec, ctx) { await writeSkew(rec, ctx, 'rc'); },
  },
  'postgres-connections-and-drop': {
    library: 'postgres', behaviors: ['postgres__database'],
    note: 'CREATE DATABASE in a transaction block, then with CONNECTION LIMIT 2; three sessions of a non-superuser connect; one leaves and another connects; DROP DATABASE refused, then WITH (FORCE); a connection to the dropped database.',
    async record(rec, ctx) { await connectionsAndDrop(rec, ctx); },
  },
  'postgres-ddl-lock-timeout': {
    library: 'postgres', behaviors: ['postgres__ddl-lock'],
    note: 'r1 holds ACCESS SHARE in a transaction; ALTER TABLE (lock_timeout 1 s) waits; r2\'s SELECT queues behind it until the lock_timeout fires.',
    async record(rec, ctx) { await ddlQueue(rec, ctx, true); },
  },
  'postgres-ddl-gets-lock': {
    library: 'postgres', behaviors: ['postgres__ddl-lock'],
    note: 'r1 holds ACCESS SHARE; ALTER TABLE in a transaction waits; r2 queues; r1 commits, the DDL gets its lock, commits, and r2 is served.',
    async record(rec, ctx) { await ddlQueue(rec, ctx, false); },
  },
};

/** Wrong model variants declared by the check specifications, and the traces each must be rejected by. */
const WRONG = [
  { library: 'sqlite', behaviors: ['sqlite-check-wrong-checkpoint-ignores-readers'], traces: ['sqlite-snapshot-checkpoint'],
    belief: 'A checkpoint always copies the whole WAL (open read snapshots do not hold it back).' },
  { library: 'postgres', behaviors: ['postgres-check-wrong-readers-jump-queue'], traces: ['postgres-ddl-gets-lock'],
    belief: 'A SELECT is granted whenever no exclusive lock is held, even while an ALTER TABLE waits for one.' },
];

// ----- PostgreSQL helpers ---------------------------------------------------------------------------------------

/** @param {any} ctx @param {string} [db] @param {{user?: string, password?: string}} [as] */
const pg = (ctx, db, as = {}) => within(connect({ ...ctx.pg, database: db ?? ctx.db, ...(as.user ? { user: as.user, password: as.password ?? '' } : {}) }), 5000, 'connecting');
const LEVEL = { rc: 'READ COMMITTED', rr: 'REPEATABLE READ', ser: 'SERIALIZABLE' };

/** @param {any} conn */
async function resetKv(conn) {
  await conn.query('DROP TABLE IF EXISTS kv; CREATE TABLE kv(k text PRIMARY KEY, v int NOT NULL); INSERT INTO kv VALUES (\'a\', 1), (\'b\', 1);');
}

/** @param {Recorder} rec @param {any} ctx @param {'rc'|'rr'} level @param {boolean} readFirst */
async function visibility(rec, ctx, level, readFirst) {
  const setup = await pg(ctx); await resetKv(setup); setup.close();
  const t1 = await pg(ctx), t2 = await pg(ctx);
  const read = async () => { rec.add('postgres__read', { tx: 't1', key: 'a' }); const r = await within(t1.query('SELECT v FROM kv WHERE k = \'a\''), 5000, 'a read'); rec.add('postgres__read-result', { tx: 't1', key: 'a', value: Number(r.rows[0][0]) }); };
  rec.add('postgres__begin', { tx: 't1', level }); await t1.query(`BEGIN ISOLATION LEVEL ${LEVEL[level]}`);
  rec.add('postgres__begin', { tx: 't2', level: 'rc' }); await t2.query('BEGIN ISOLATION LEVEL READ COMMITTED');
  if (readFirst) await read();
  rec.add('postgres__write', { tx: 't2', key: 'a', value: 5 }); await within(t2.query('UPDATE kv SET v = 5 WHERE k = \'a\''), 5000, 'an update'); rec.add('postgres__write-ok', { tx: 't2' });
  rec.add('postgres__commit', { tx: 't2' }); await t2.query('COMMIT'); rec.add('postgres__committed', { tx: 't2' });
  await read();
  rec.add('postgres__commit', { tx: 't1' }); await t1.query('COMMIT'); rec.add('postgres__committed', { tx: 't1' });
  t1.close(); t2.close();
}

/** @param {Recorder} rec @param {any} ctx @param {'rc'|'ser'} level */
async function writeSkew(rec, ctx, level) {
  const setup = await pg(ctx); await resetKv(setup); setup.close();
  const c = { t1: await pg(ctx), t2: await pg(ctx) };
  /** Run one statement of a transaction; an error with a SQLSTATE is returned, not thrown. @param {'t1'|'t2'} tx @param {string} sql */
  const run = async (tx, sql) => { try { return { r: await within(c[tx].query(sql), 5000, sql) }; } catch (e) { if (e instanceof PgError) return { e }; throw e; } };
  /** @param {'t1'|'t2'} tx @param {{e?: PgError}} res */
  const failed = (tx, res) => { if (!res.e) return false; if (res.e.code !== '40001') throw res.e; rec.observed[`${tx}-40001-at`] = rec.rows[rec.rows.length - 1].event; rec.add('postgres__serialization-failure', { tx }); return true; };
  for (const tx of /** @type {const} */ (['t1', 't2'])) { rec.add('postgres__begin', { tx, level }); await c[tx].query(`BEGIN ISOLATION LEVEL ${LEVEL[level]}`); }
  /** @type {Record<string, boolean>} */
  const dead = {};
  for (const key of ['a', 'b']) for (const tx of /** @type {const} */ (['t1', 't2'])) {
    if (dead[tx]) continue;
    rec.add('postgres__read', { tx, key });
    const res = await run(tx, `SELECT v FROM kv WHERE k = '${key}'`);
    if (failed(tx, res)) { dead[tx] = true; continue; }
    rec.add('postgres__read-result', { tx, key, value: Number(/** @type {any} */ (res.r).rows[0][0]) });
  }
  for (const [tx, key] of /** @type {const} */ ([['t1', 'a'], ['t2', 'b']])) {
    if (dead[tx]) continue;
    rec.add('postgres__write', { tx, key, value: 0 });
    const res = await run(tx, `UPDATE kv SET v = 0 WHERE k = '${key}'`);
    if (failed(tx, res)) { dead[tx] = true; continue; }
    rec.add('postgres__write-ok', { tx });
  }
  for (const tx of /** @type {const} */ (['t1', 't2'])) {
    if (dead[tx]) { await c[tx].query('ROLLBACK'); continue; }
    rec.add('postgres__commit', { tx });
    const res = await run(tx, 'COMMIT');
    if (failed(tx, res)) continue;
    rec.add('postgres__committed', { tx });
  }
  const check = await pg(ctx);
  rec.observed.final = Object.fromEntries((await check.query('SELECT k, v FROM kv ORDER BY k')).rows.map((r) => [r[0], Number(r[1])]));
  check.close(); c.t1.close(); c.t2.close();
}

/** @param {Recorder} rec @param {any} ctx */
async function connectionsAndDrop(rec, ctx) {
  const admin = await pg(ctx);
  const dbName = `${ctx.db}_limited`;
  const role = `${ctx.db}_user`;
  const password = 'fidelity';
  await admin.query(`DROP DATABASE IF EXISTS ${dbName} WITH (FORCE)`);
  await admin.query(`DROP ROLE IF EXISTS ${role}`);
  await admin.query(`CREATE ROLE ${role} LOGIN PASSWORD '${password}'`);
  const expectError = async (/** @type {Promise<any>} */ p, /** @type {string} */ code) => {
    try { await p; } catch (e) { if (e instanceof PgError && e.code === code) return true; throw e; }
    throw new Error(`expected SQLSTATE ${code}`);
  };
  try {
    rec.add('postgres__create-db', { inTx: true });
    await admin.query('BEGIN');
    await expectError(admin.query(`CREATE DATABASE ${dbName}`), '25001');
    await admin.query('ROLLBACK');
    rec.add('postgres__create-db-refused');
    rec.add('postgres__create-db', { inTx: false }); await admin.query(`CREATE DATABASE ${dbName} CONNECTION LIMIT 2`); rec.add('postgres__db-created');
    const as = { user: role, password };
    /** @type {Record<string, any>} */
    const sessions = {};
    const tryConnect = async (/** @type {string} */ conn) => {
      rec.add('postgres__connect', { conn });
      try { sessions[conn] = await pg(ctx, dbName, as); rec.add('postgres__connected', { conn }); } catch (e) {
        if (!(e instanceof PgError)) throw e;
        if (e.code === '53300') rec.add('postgres__too-many-connections', { conn });
        else if (e.code === '3D000') rec.add('postgres__db-missing', { conn });
        else throw e;
      }
    };
    await tryConnect('c1'); await tryConnect('c2'); await tryConnect('c3');
    rec.add('postgres__disconnect', { conn: 'c1' }); sessions.c1.close();
    // The server ends a backend asynchronously: wait until it no longer counts c1.
    for (let i = 0; i < 50; i++) {
      const n = Number((await admin.query(`SELECT count(*) FROM pg_stat_activity WHERE datname = '${dbName}'`)).rows[0][0]);
      if (n <= 1) break;
      await sleep(50);
    }
    await tryConnect('c4');
    rec.add('postgres__drop-db', { force: false });
    await expectError(admin.query(`DROP DATABASE ${dbName}`), '55006');
    rec.add('postgres__db-in-use');
    rec.add('postgres__drop-db', { force: true }); await admin.query(`DROP DATABASE ${dbName} WITH (FORCE)`); rec.add('postgres__db-dropped');
    await tryConnect('c5');
    for (const s of Object.values(sessions)) s.kill();
  } finally {
    await admin.query(`DROP DATABASE IF EXISTS ${dbName} WITH (FORCE)`).catch(() => {});
    await admin.query(`DROP ROLE IF EXISTS ${role}`).catch(() => {});
    admin.close();
  }
}

/** @param {Recorder} rec @param {any} ctx @param {boolean} timeout */
async function ddlQueue(rec, ctx, timeout) {
  const setup = await pg(ctx);
  await setup.query('DROP TABLE IF EXISTS ddl_t; CREATE TABLE ddl_t(x int); INSERT INTO ddl_t VALUES (1);');
  setup.close();
  const r1 = await pg(ctx), d = await pg(ctx), r2 = await pg(ctx);
  /** Watch whether a pending query has answered, without awaiting it. @param {Promise<any>} p */
  const watch = (p) => { const w = { done: false, error: /** @type {any} */ (null), p: p.then(() => { w.done = true; }, (e) => { w.done = true; w.error = e; }) }; return w; };
  const waiting = async (/** @type {number} */ n) => {
    for (let i = 0; i < 100; i++) {
      const r = await setup2.query("SELECT count(*) FROM pg_locks WHERE NOT granted AND relation = 'ddl_t'::regclass");
      if (Number(r.rows[0][0]) >= n) return;
      await sleep(20);
    }
    throw new Error(`fewer than ${n} sessions waiting for a lock`);
  };
  const setup2 = await pg(ctx);
  rec.add('postgres__lock-share', { who: 'r1' }); await r1.query('BEGIN; SELECT * FROM ddl_t'); rec.add('postgres__share-granted', { who: 'r1' });
  rec.add('postgres__lock-exclusive', { who: 'd' });
  await d.query(timeout ? 'SET lock_timeout = \'1s\'' : 'SET lock_timeout = \'10s\'');
  const ddl = watch(d.query(timeout ? 'ALTER TABLE ddl_t ADD COLUMN y int' : 'BEGIN; ALTER TABLE ddl_t ADD COLUMN y int'));
  await waiting(1);
  rec.add('postgres__lock-share', { who: 'r2' });
  const read2 = watch(r2.query('BEGIN; SELECT * FROM ddl_t'));
  await waiting(2);
  rec.observed.r2BlockedBehindDdl = !read2.done;
  if (timeout) {
    await within(ddl.p, 5000, 'the DDL timing out');
    if (!(ddl.error instanceof PgError) || ddl.error.code !== '55P03') throw new Error(`expected 55P03, got ${ddl.error?.code ?? 'success'}`);
    rec.add('postgres__lock-timer', { who: 'd' }); rec.add('postgres__lock-timeout', { who: 'd' });
    await within(read2.p, 5000, 'r2 being served');
    rec.add('postgres__share-granted', { who: 'r2' });
    rec.add('postgres__release', { who: 'r1' }); await r1.query('COMMIT'); rec.add('postgres__released', { who: 'r1' });
    rec.add('postgres__release', { who: 'r2' }); await r2.query('COMMIT'); rec.add('postgres__released', { who: 'r2' });
  } else {
    rec.add('postgres__release', { who: 'r1' }); await r1.query('COMMIT'); rec.add('postgres__released', { who: 'r1' });
    await within(ddl.p, 5000, 'the DDL getting its lock');
    if (ddl.error) throw ddl.error;
    rec.add('postgres__exclusive-granted', { who: 'd' });
    rec.observed.r2StillBlockedWhileDdlHolds = !read2.done;
    rec.add('postgres__release', { who: 'd' }); await d.query('COMMIT'); rec.add('postgres__released', { who: 'd' });
    await within(read2.p, 5000, 'r2 being served');
    if (read2.error) throw read2.error;
    rec.add('postgres__share-granted', { who: 'r2' });
    rec.add('postgres__release', { who: 'r2' }); await r2.query('COMMIT'); rec.add('postgres__released', { who: 'r2' });
  }
  r1.close(); d.close(); r2.close(); setup2.close();
}

// ---------------------------------------------------------------------------------------------------------------
// Running
// ---------------------------------------------------------------------------------------------------------------

/** The model of a library's check specification (libraries/<library>/spec.jsonc, which imports the library). @param {string} library */
async function checkModel(library) {
  setLibraryReader(readLibraryFile);
  const data = await createWorkspace(LIBRARIES).read(library);
  const project = new Project({ name: library, specText: data.spec.text });
  if (!project.model || project.errorCount) throw new Error(`libraries/${library}/spec.jsonc does not validate (${project.errorCount} errors)`);
  return project.model;
}

const traceFile = (/** @type {string} */ name) => path.join(LIBRARIES, TRACES[name].library, 'fidelity', `${name}.jsonl`);

/**
 * @param {any} model @param {string[]} behaviors @param {string} name
 * @returns {{name: string, missing?: boolean, malformed?: string[], digest?: string, rows?: number, verdict?: string, divergence?: {kind: string, row: number, explanation: string}}}
 */
function replay(model, behaviors, name) {
  const file = traceFile(name);
  if (!fs.existsSync(file)) return { name, missing: true };
  const text = fs.readFileSync(file, 'utf8');
  const parsed = parseRecordedTrace(text);
  if (parsed.problems.length) return { name, malformed: parsed.problems };
  const r = replayRecordedTrace(model, { behaviors }, parsed.rows, { untimed: true });
  return {
    name, digest: traceDigest(text), rows: parsed.rows.length,
    verdict: r.first ? 'diverges' : 'replays',
    ...(r.first ? { divergence: { kind: r.first.kind, row: r.first.stepIndex, explanation: r.first.explanation } } : {}),
  };
}

async function main() {
  const { values } = parseArgs({ options: { engine: { type: 'string', default: 'all' }, record: { type: 'boolean' }, 'pg-url': { type: 'string' }, json: { type: 'boolean' } } });
  const engines = values.engine === 'all' ? ['sqlite', 'postgres'] : [String(values.engine)];
  if (!engines.every((e) => e === 'sqlite' || e === 'postgres')) { console.error('--engine is sqlite, postgres or all'); process.exit(2); }
  const limit = Number(process.env.EXEGRA_FIDELITY_TIMEOUT_S ?? 120);
  const killer = setTimeout(() => { console.error(`library-fidelity: stopped after ${limit} s`); process.exit(1); }, limit * 1000);
  killer.unref();

  /** @type {any} */
  const report = { recorded: [], replays: [], wrong: [], failures: [] };
  if (values.record) {
    for (const engine of engines) {
      /** @type {any} */
      let ctx = {};
      /** @type {any} */
      let admin = null;
      if (engine === 'postgres') {
        const url = values['pg-url'] ?? process.env.EXEGRA_FIDELITY_PG_URL ?? DEFAULT_PG_URL;
        const p = parsePgUrl(url);
        ctx = { pg: p, db: `exegra_fidelity_${process.pid}` };
        admin = await within(connect(p), 5000, 'connecting to PostgreSQL');
        ctx.serverVersion = (await admin.query('SHOW server_version')).rows[0][0];
        await admin.query(`CREATE DATABASE ${ctx.db}`);
      }
      /** @type {Record<string, any>} */
      const meta = { engine, version: engine === 'sqlite' ? process.versions.sqlite : ctx.serverVersion, node: process.version, traces: {} };
      try {
        for (const [name, t] of Object.entries(TRACES)) {
          if (t.library !== engine) continue;
          const rec = new Recorder();
          await t.record(rec, ctx);
          fs.mkdirSync(path.dirname(traceFile(name)), { recursive: true });
          fs.writeFileSync(traceFile(name), rec.text());
          meta.traces[name] = { note: t.note, behaviors: t.behaviors, rows: rec.rows.length, digest: traceDigest(rec.text()), observed: rec.observed };
          report.recorded.push({ name, rows: rec.rows.length, observed: rec.observed });
        }
      } finally {
        if (admin) { await admin.query(`DROP DATABASE IF EXISTS ${ctx.db} WITH (FORCE)`).catch(() => {}); admin.close(); }
      }
      fs.writeFileSync(path.join(LIBRARIES, engine, 'fidelity', 'recorded.json'), `${JSON.stringify(meta, null, 2)}\n`);
    }
  }

  for (const engine of engines) {
    const model = await checkModel(engine);
    for (const [name, t] of Object.entries(TRACES)) {
      if (t.library !== engine) continue;
      const r = replay(model, t.behaviors, name);
      report.replays.push(r);
      if (r.verdict !== 'replays') report.failures.push(`${name}: expected to replay through ${t.behaviors.join(', ')}, got ${r.verdict ?? (r.missing ? 'no trace (run with --record)' : 'a malformed trace')}`);
    }
    for (const w of WRONG) {
      if (w.library !== engine) continue;
      for (const name of w.traces) {
        const r = replay(model, w.behaviors, name);
        report.wrong.push({ variant: w.behaviors.join(', '), belief: w.belief, ...r });
        if (r.verdict !== 'diverges') report.failures.push(`${name}: the wrong variant ${w.behaviors.join(', ')} should diverge, got ${r.verdict ?? 'no trace'}`);
      }
    }
  }
  clearTimeout(killer);
  if (values.json) console.log(JSON.stringify(report, null, 2));
  else {
    for (const r of report.recorded) console.log(`recorded ${r.name} (${r.rows} rows) ${JSON.stringify(r.observed)}`);
    for (const r of report.replays) console.log(`${r.verdict === 'replays' ? 'ok  ' : 'FAIL'} ${r.name}: ${r.verdict ?? 'missing'}${r.divergence ? ` (${r.divergence.kind} at row ${r.divergence.row}: ${r.divergence.explanation})` : ''}`);
    for (const r of report.wrong) console.log(`${r.verdict === 'diverges' ? 'ok  ' : 'FAIL'} wrong variant ${r.variant} on ${r.name}: ${r.verdict ?? 'missing'}${r.divergence ? ` (${r.divergence.kind} at row ${r.divergence.row}: ${r.divergence.explanation})` : ''}`);
    for (const f of report.failures) console.log(`failure: ${f}`);
  }
  process.exit(report.failures.length ? 1 : 0);
}

main().catch((e) => { console.error(e); process.exit(1); });
