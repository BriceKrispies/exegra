#!/usr/bin/env node
// Fidelity of the model libraries against the real engines (WG-6420, WG-6438, docs/model-libraries.md).
//
//   node tools/library-fidelity.js [--engine sqlite|postgres|all] [--record] [--only <trace>] [--pg-url <url>] [--json]
//
// With --record, the scenarios below run on real SQLite (node:sqlite, the SQLite built into Node) and on a real
// PostgreSQL server (--pg-url, default the local container of the Strata repository; a scratch database and, where
// needed, a scratch role are created and dropped), and each run is written as a recorded trace,
// libraries/<library>/fidelity/<name>.jsonl: JSON Lines rows {seq, event, payload}. Every row is stamped with the
// time it was observed (a high-resolution wall clock shared by the worker threads), and the rows are written in the
// order of those times, not in the order the harness code happened to add them: an answer that arrives on another
// connection or thread takes its place by when it arrived. The events are the library's own: what a client sent,
// and what the engine answered. The recording also updates the trace's digest in the check specification.
//
// A recording is refused (the run fails, nothing is written for that trace) when the engine contradicts what the
// scenario states about it: whether a statement blocked or answered at once, whether a waiter waited, and the exact
// error code it got (SQLITE_BUSY 5 versus SQLITE_BUSY_SNAPSHOT 517, SQLSTATE 40001, 40P01, 55P03, 53300, 42P04 ...).
// A run that the engine resolved differently (a waiter that won a race the scenario needs it to lose) is refused
// the same way; record again.
//
// Then, with or without --record, every `replays` claim of the check specifications (libraries/<library>/spec.jsonc,
// which import the libraries) is evaluated here: its trace must replay through the claim's machines without a
// divergence, and each of its negatives that enables library faults (wrong beliefs about the engine, as
// enable-transition faults of the library) must diverge, at a point the report names. Every trace below must be
// the trace of some replays claim. The exit status is 1 when an expectation fails.
//
// Timers are recorded as the engine shows them: the busy timeout of a SQLite connection, a retry of its busy handler
// that got the lock, the lock_timeout and deadlock_timeout of a PostgreSQL session appear as their own event
// (sqlite__busy-timeout, sqlite__busy-retry, postgres__lock-timer, postgres__deadlock-check) just before the
// answer they caused, since nothing else observes them.
//
// Long-running pieces have their own limits: each step waits at most a few seconds, the crashing SQLite child process
// is killed, and the whole run stops after 120 s (EXEGRA_FIDELITY_TIMEOUT_S).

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
/** Milliseconds on a clock shared by the main thread and worker threads. */
const now = () => performance.timeOrigin + performance.now();
/** A timer's row sits just before the answer it caused. */
const justBefore = (/** @type {number} */ t) => t - 0.001;

/** The engine contradicted the scenario: the recording is refused. */
class Refused extends Error {}
/** @param {boolean} ok @param {string} what */
function expect(ok, what) { if (!ok) throw new Refused(`recording refused: ${what}`); }

/** The rows of one recorded run, each stamped with the time it was observed. */
class Recorder {
  constructor() { /** @type {{t: number, n: number, event: string, payload?: Record<string, any>}[]} */ this.rows = []; /** @type {Record<string, any>} */ this.observed = {}; }
  /** @param {string} event @param {Record<string, any>} [payload] @param {number} [t] the time it was observed (now by default) */
  add(event, payload, t = now()) { this.rows.push({ t, n: this.rows.length, event, ...(payload && Object.keys(payload).length ? { payload } : {}) }); }
  /** The rows in the order of their times (ties in the order added), numbered. */
  ordered() { return [...this.rows].sort((x, y) => x.t - y.t || x.n - y.n).map((r, seq) => ({ seq, event: r.event, ...(r.payload ? { payload: r.payload } : {}) })); }
  text() { return this.ordered().map((r) => JSON.stringify(r)).join('\n') + '\n'; }
}

/** A step that must finish within `ms`, or the run fails with `what`. @template T @param {Promise<T>} p @param {number} ms @param {string} what @returns {Promise<T>} */
function within(p, ms, what) {
  return Promise.race([p, new Promise((_, rej) => setTimeout(() => rej(new Refused(`recording refused: ${what} did not happen within ${ms} ms`)), ms))]);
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

/** Run `fn` on a SQLite connection and return its error code (0 when it succeeded) and how long it took. @param {() => void} fn */
function timed(fn) {
  const t0 = now();
  try { fn(); return { code: 0, ms: now() - t0, t: now() }; } catch (e) {
    const code = /** @type {any} */ (e).errcode;
    if (typeof code !== 'number') throw e;
    return { code, ms: now() - t0, t: now() };
  }
}

/**
 * A writer connection in a worker thread, so that it can wait for the lock while the main thread goes on. Messages
 * carry the time (on the shared clock) each thing happened. With `holdMs`, the worker commits that long after it
 * gets the lock, on its own.
 * @param {string} file @param {number} busyMs @param {number|null} holdMs
 */
function writerWorker(file, busyMs, holdMs) {
  const worker = new Worker(`
    const { parentPort, workerData } = require('node:worker_threads');
    const { DatabaseSync } = require('node:sqlite');
    const now = () => performance.timeOrigin + performance.now();
    const db = new DatabaseSync(workerData.file);
    db.exec('PRAGMA busy_timeout=' + workerData.busyMs);
    const commit = () => {
      parentPort.postMessage({ kind: 'committing', t: now() });
      db.exec('INSERT INTO t VALUES (2)'); db.exec('COMMIT');
      parentPort.postMessage({ kind: 'committed', t: now() });
    };
    parentPort.on('message', (m) => {
      if (m === 'begin') {
        const t0 = now();
        parentPort.postMessage({ kind: 'asked', t: t0 });
        try { db.exec('BEGIN IMMEDIATE'); } catch (e) { parentPort.postMessage({ kind: 'error', code: e.errcode, t: now(), waitedMs: now() - t0 }); return; }
        parentPort.postMessage({ kind: 'granted', t: now(), waitedMs: now() - t0 });
        if (workerData.holdMs !== null) { Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, workerData.holdMs); commit(); }
      }
      if (m === 'commit') commit();
    });`, { eval: true, workerData: { file, busyMs, holdMs } });
  /** @type {any[]} */
  const inbox = [];
  /** @type {(() => void)|null} */
  let wake = null;
  worker.on('message', (m) => { inbox.push(m); if (wake) { const w = wake; wake = null; w(); } });
  /** The next message of the given kind (earlier messages of other kinds are kept). @param {string} kind @returns {Promise<any>} */
  const next = (kind) => new Promise((resolve) => {
    const look = () => { const i = inbox.findIndex((m) => m.kind === kind); if (i >= 0) { resolve(inbox.splice(i, 1)[0]); return true; } return false; };
    if (!look()) { const again = () => { if (!look()) wake = again; }; wake = again; }
  });
  const has = (/** @type {string} */ kind) => inbox.some((m) => m.kind === kind);
  return { post: (/** @type {string} */ m) => worker.postMessage(m), next, has, terminate: () => worker.terminate() };
}

/** @type {Record<string, {library: string, record: (rec: Recorder, ctx: any) => Promise<void>, note: string}>} */
const TRACES = {
  'sqlite-lock-busy': {
    library: 'sqlite',
    note: 'B begins a write while A holds the lock; B waits until its busy timeout (200 ms) expires, before A commits, and gets SQLITE_BUSY.',
    async record(rec) {
      const { DatabaseSync } = await sqlite();
      const file = path.join(scratch('lock'), 'db.sqlite');
      const a = openWal(DatabaseSync, file, 200);
      a.exec('CREATE TABLE t(x)');
      const b = openWal(DatabaseSync, file, 200);
      rec.add('sqlite__begin-write', { conn: 'a' }); a.exec('BEGIN IMMEDIATE'); rec.add('sqlite__write-granted', { conn: 'a' });
      a.exec('INSERT INTO t VALUES (1)');
      rec.add('sqlite__begin-write', { conn: 'b' });
      const r = timed(() => b.exec('BEGIN IMMEDIATE'));
      expect(r.code === SQLITE_BUSY, `B's BEGIN IMMEDIATE returned code ${r.code}, not SQLITE_BUSY (5)`);
      expect(r.ms >= 150, `B got SQLITE_BUSY after ${Math.round(r.ms)} ms, without waiting for its 200 ms busy timeout`);
      rec.observed.busyAfterMs = Math.round(r.ms);
      rec.add('sqlite__busy-timeout', { conn: 'b' }, justBefore(r.t)); rec.add('sqlite__busy', { conn: 'b' }, r.t);
      rec.add('sqlite__commit', { conn: 'a' }); a.exec('COMMIT'); rec.add('sqlite__committed', { conn: 'a' });
      a.close(); b.close();
    },
  },
  'sqlite-lock-wait': {
    library: 'sqlite',
    note: 'B (in a worker thread, busy timeout 5 s) begins a write while A holds the lock and waits; A commits 300 ms later and a retry of B\'s busy handler gets the lock.',
    async record(rec) {
      const { DatabaseSync } = await sqlite();
      const file = path.join(scratch('wait'), 'db.sqlite');
      const a = openWal(DatabaseSync, file, 5000);
      a.exec('CREATE TABLE t(x)');
      const b = writerWorker(file, 5000, null);
      rec.add('sqlite__begin-write', { conn: 'a' }); a.exec('BEGIN IMMEDIATE'); rec.add('sqlite__write-granted', { conn: 'a' });
      a.exec('INSERT INTO t VALUES (1)');
      b.post('begin');
      const asked = await within(b.next('asked'), 5000, 'B asking for the lock');
      rec.add('sqlite__begin-write', { conn: 'b' }, asked.t);
      await sleep(300);
      expect(!b.has('granted') && !b.has('error'), 'B was answered while A held the lock');
      rec.add('sqlite__commit', { conn: 'a' }); a.exec('COMMIT'); rec.add('sqlite__committed', { conn: 'a' });
      const g = await within(b.next('granted'), 5000, 'B getting the lock');
      expect(g.waitedMs >= 250, `B got the lock after ${Math.round(g.waitedMs)} ms, without waiting for A`);
      rec.observed.waitedMs = Math.round(g.waitedMs);
      rec.add('sqlite__busy-retry', { conn: 'b' }, justBefore(g.t)); rec.add('sqlite__write-granted', { conn: 'b' }, g.t);
      b.post('commit');
      const c0 = await within(b.next('committing'), 5000, 'B committing');
      const c1 = await within(b.next('committed'), 5000, 'B committing');
      rec.add('sqlite__commit', { conn: 'b' }, c0.t); rec.add('sqlite__committed', { conn: 'b' }, c1.t);
      await b.terminate();
      a.close();
    },
  },
  'sqlite-lock-barge': {
    library: 'sqlite',
    note: 'B and C (worker threads, busy timeout 5 s) wait while A holds the lock; A commits and D, asking at once with no busy timeout, gets the lock before either waiter; after D commits, B and C get it in the order their busy handlers retry.',
    async record(rec) {
      const { DatabaseSync } = await sqlite();
      const file = path.join(scratch('barge'), 'db.sqlite');
      const a = openWal(DatabaseSync, file, 5000);
      a.exec('CREATE TABLE t(x)');
      const d = openWal(DatabaseSync, file, 0);
      const w = { b: writerWorker(file, 5000, 50), c: writerWorker(file, 5000, 50) };
      rec.add('sqlite__begin-write', { conn: 'a' }); a.exec('BEGIN IMMEDIATE'); rec.add('sqlite__write-granted', { conn: 'a' });
      a.exec('INSERT INTO t VALUES (1)');
      for (const conn of /** @type {const} */ (['b', 'c'])) {
        w[conn].post('begin');
        const asked = await within(w[conn].next('asked'), 5000, `${conn} asking for the lock`);
        rec.add('sqlite__begin-write', { conn }, asked.t);
      }
      await sleep(200);
      for (const conn of /** @type {const} */ (['b', 'c'])) expect(!w[conn].has('granted') && !w[conn].has('error'), `${conn} was answered while A held the lock`);
      rec.add('sqlite__commit', { conn: 'a' }); a.exec('COMMIT'); rec.add('sqlite__committed', { conn: 'a' });
      rec.add('sqlite__begin-write', { conn: 'd' });
      const r = timed(() => d.exec('BEGIN IMMEDIATE'));
      expect(r.code === 0, `D did not get the free lock at once (code ${r.code}): a waiter took it first`);
      rec.add('sqlite__write-granted', { conn: 'd' }, r.t);
      await sleep(50);
      d.exec('INSERT INTO t VALUES (3)');
      rec.add('sqlite__commit', { conn: 'd' }); d.exec('COMMIT'); const dDone = now(); rec.add('sqlite__committed', { conn: 'd' }, dDone);
      /** @type {Record<string, number>} */
      const grantedAt = {};
      for (const conn of /** @type {const} */ (['b', 'c'])) {
        const g = await within(w[conn].next('granted'), 8000, `${conn} getting the lock`);
        expect(g.t > dDone, `${conn} got the lock before D committed`);
        grantedAt[conn] = g.t;
        rec.add('sqlite__busy-retry', { conn }, justBefore(g.t)); rec.add('sqlite__write-granted', { conn }, g.t);
        const c0 = await within(w[conn].next('committing'), 5000, `${conn} committing`);
        const c1 = await within(w[conn].next('committed'), 5000, `${conn} committing`);
        rec.add('sqlite__commit', { conn }, c0.t); rec.add('sqlite__committed', { conn }, c1.t);
      }
      rec.observed.waiterOrder = Object.entries(grantedAt).sort((x, y) => x[1] - y[1]).map(([k]) => k);
      await w.b.terminate(); await w.c.terminate();
      a.close(); d.close();
    },
  },
  'sqlite-upgrade-busy': {
    library: 'sqlite',
    note: 'W holds the write lock; R (busy timeout 2 s) opens a read transaction and writes in it: SQLITE_BUSY at once. W commits; R writes again: SQLITE_BUSY_SNAPSHOT at once.',
    async record(rec) {
      const { DatabaseSync } = await sqlite();
      const file = path.join(scratch('upbusy'), 'db.sqlite');
      const w = openWal(DatabaseSync, file, 2000);
      w.exec('CREATE TABLE t(x)');
      const r = openWal(DatabaseSync, file, 2000);
      const count = (/** @type {any} */ db) => db.prepare('SELECT count(*) AS n FROM t').get().n;
      rec.add('sqlite__begin-write', { conn: 'w' }); w.exec('BEGIN IMMEDIATE'); rec.add('sqlite__write-granted', { conn: 'w' });
      w.exec('INSERT INTO t VALUES (1)');
      rec.add('sqlite__read-begin'); r.exec('BEGIN'); rec.add('sqlite__read-result', { rows: count(r) });
      rec.add('sqlite__write-in-read', { conn: 'r' });
      const u = timed(() => r.exec('INSERT INTO t VALUES (2)'));
      expect(u.code === SQLITE_BUSY, `the upgrade while W holds the lock returned code ${u.code}, not SQLITE_BUSY (5)`);
      expect(u.ms < 200, `the upgrade got SQLITE_BUSY after ${Math.round(u.ms)} ms: it waited (busy timeout 2 s)`);
      rec.observed.busyAfterMs = Math.round(u.ms);
      rec.add('sqlite__busy', { conn: 'r' }, u.t);
      rec.add('sqlite__commit', { conn: 'w' }); w.exec('COMMIT'); rec.add('sqlite__committed', { conn: 'w' });
      rec.add('sqlite__write-in-read', { conn: 'r' });
      const s = timed(() => r.exec('INSERT INTO t VALUES (3)'));
      expect(s.code === SQLITE_BUSY_SNAPSHOT, `the upgrade with a stale snapshot returned code ${s.code}, not SQLITE_BUSY_SNAPSHOT (517)`);
      expect(s.ms < 200, `SQLITE_BUSY_SNAPSHOT came after ${Math.round(s.ms)} ms: it waited`);
      rec.add('sqlite__busy-snapshot', undefined, s.t);
      rec.add('sqlite__read-end'); r.exec('ROLLBACK');
      w.close(); r.close();
    },
  },
  'sqlite-upgrade-ok': {
    library: 'sqlite',
    note: 'W commits a row; R opens a read transaction, writes in it while no one holds the lock, and commits; a later read sees both rows.',
    async record(rec) {
      const { DatabaseSync } = await sqlite();
      const file = path.join(scratch('upok'), 'db.sqlite');
      const w = openWal(DatabaseSync, file, 2000);
      w.exec('CREATE TABLE t(x)');
      const r = openWal(DatabaseSync, file, 2000);
      const count = (/** @type {any} */ db) => db.prepare('SELECT count(*) AS n FROM t').get().n;
      rec.add('sqlite__commit-txn', { conn: 'w' }); w.exec('INSERT INTO t VALUES (1)'); rec.add('sqlite__txn-committed', { rows: count(w) });
      rec.add('sqlite__read-begin'); r.exec('BEGIN'); rec.add('sqlite__read-result', { rows: count(r) });
      rec.add('sqlite__write-in-read', { conn: 'r' });
      const u = timed(() => r.exec('INSERT INTO t VALUES (2)'));
      expect(u.code === 0, `the upgrade with the lock free and a current snapshot returned code ${u.code}`);
      rec.add('sqlite__write-granted', { conn: 'r' }, u.t);
      rec.add('sqlite__commit', { conn: 'r' }); r.exec('COMMIT'); rec.add('sqlite__committed', { conn: 'r' });
      rec.add('sqlite__read'); rec.add('sqlite__read-result', { rows: count(r) });
      w.close(); r.close();
    },
  },
  'sqlite-snapshot-checkpoint': {
    library: 'sqlite',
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
      expect(rec.observed.checkpoints[0].log !== rec.observed.checkpoints[0].checkpointed, 'the checkpoint during the read transaction copied the whole WAL');
      rec.add('sqlite__read'); rec.add('sqlite__read-result', { rows: count(r) });
      commit();
      rec.add('sqlite__read-end'); r.exec('COMMIT');
      checkpoint();
      rec.add('sqlite__read'); rec.add('sqlite__read-result', { rows: count(r) });
      w.close(); r.close();
    },
  },
  'sqlite-busy-snapshot': {
    library: 'sqlite',
    note: 'A read transaction whose snapshot is stale tries to write while no one holds the lock: SQLITE_BUSY_SNAPSHOT at once, though its busy timeout is 2 s.',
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
      rec.add('sqlite__write-in-read', { conn: 'r' });
      const s = timed(() => r.exec('INSERT INTO t VALUES (3)'));
      expect(s.code === SQLITE_BUSY_SNAPSHOT, `the write in a stale read transaction returned code ${s.code}, not SQLITE_BUSY_SNAPSHOT (517)`);
      expect(s.ms < 500, `SQLITE_BUSY_SNAPSHOT came after ${Math.round(s.ms)} ms: it waited`);
      rec.observed.errcode = s.code;
      rec.observed.failedAfterMs = Math.round(s.ms);
      rec.add('sqlite__busy-snapshot', undefined, s.t);
      rec.add('sqlite__read-end'); r.exec('ROLLBACK');
      w.close(); r.close();
    },
  },
  'sqlite-process-crash': {
    library: 'sqlite',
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
    library: 'sqlite',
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
    library: 'postgres',
    note: 't1 (REPEATABLE READ) reads a, t2 (READ COMMITTED) sets a = 5 and commits, t1 reads a again.',
    record: (rec, ctx) => mvcc(rec, ctx, [
      { tx: 't1', op: 'begin', level: 'rr' }, { tx: 't2', op: 'begin', level: 'rc' },
      { tx: 't1', op: 'read', key: 'a' }, { tx: 't2', op: 'write', key: 'a', value: 5 }, { tx: 't2', op: 'commit' },
      { tx: 't1', op: 'read', key: 'a' }, { tx: 't1', op: 'commit' },
    ]),
  },
  'postgres-snapshot-at-first-read': {
    library: 'postgres',
    note: 't1 begins REPEATABLE READ, then t2 sets a = 5 and commits, then t1 reads a for the first time: its snapshot is taken by that read, not by BEGIN.',
    record: (rec, ctx) => mvcc(rec, ctx, [
      { tx: 't1', op: 'begin', level: 'rr' }, { tx: 't2', op: 'begin', level: 'rc' },
      { tx: 't2', op: 'write', key: 'a', value: 5 }, { tx: 't2', op: 'commit' },
      { tx: 't1', op: 'read', key: 'a' }, { tx: 't1', op: 'commit' },
    ]),
  },
  'postgres-snapshot-by-write': {
    library: 'postgres',
    note: 't1 (REPEATABLE READ) first updates b; then t2 sets a = 5 and commits; t1 reads a: the snapshot was taken by t1\'s first statement, the write.',
    record: (rec, ctx) => mvcc(rec, ctx, [
      { tx: 't1', op: 'begin', level: 'rr' }, { tx: 't1', op: 'write', key: 'b', value: 7 },
      { tx: 't2', op: 'begin', level: 'rc' }, { tx: 't2', op: 'write', key: 'a', value: 5 }, { tx: 't2', op: 'commit' },
      { tx: 't1', op: 'read', key: 'a' }, { tx: 't1', op: 'commit' },
    ]),
  },
  'postgres-visibility-rc': {
    library: 'postgres',
    note: 't1 (READ COMMITTED) reads a, t2 sets a = 5 and commits, t1 reads a again.',
    record: (rec, ctx) => mvcc(rec, ctx, [
      { tx: 't1', op: 'begin', level: 'rc' }, { tx: 't2', op: 'begin', level: 'rc' },
      { tx: 't1', op: 'read', key: 'a' }, { tx: 't2', op: 'write', key: 'a', value: 5 }, { tx: 't2', op: 'commit' },
      { tx: 't1', op: 'read', key: 'a' }, { tx: 't1', op: 'commit' },
    ]),
  },
  'postgres-write-skew-ser': {
    library: 'postgres',
    note: 'Two overlapping SERIALIZABLE transactions each read a and b and set one of them to 0; the second COMMIT fails with 40001.',
    record: (rec, ctx) => mvcc(rec, ctx, [
      { tx: 't1', op: 'begin', level: 'ser' }, { tx: 't2', op: 'begin', level: 'ser' },
      { tx: 't1', op: 'read', key: 'a' }, { tx: 't2', op: 'read', key: 'a' }, { tx: 't1', op: 'read', key: 'b' }, { tx: 't2', op: 'read', key: 'b' },
      { tx: 't1', op: 'write', key: 'a', value: 0 }, { tx: 't2', op: 'write', key: 'b', value: 0 },
      { tx: 't1', op: 'commit' }, { tx: 't2', op: 'commit', error: '40001' },
    ]),
  },
  'postgres-ssi-no-overlap': {
    library: 'postgres',
    note: 'Two SERIALIZABLE transactions begin together; t2 reads a and b, clears b and commits before t1\'s first statement; t1 then reads a and b and clears a, and commits: they did not overlap, so neither fails.',
    record: (rec, ctx) => mvcc(rec, ctx, [
      { tx: 't1', op: 'begin', level: 'ser' }, { tx: 't2', op: 'begin', level: 'ser' },
      { tx: 't2', op: 'read', key: 'a' }, { tx: 't2', op: 'read', key: 'b' }, { tx: 't2', op: 'write', key: 'b', value: 0 }, { tx: 't2', op: 'commit' },
      { tx: 't1', op: 'read', key: 'a' }, { tx: 't1', op: 'read', key: 'b' }, { tx: 't1', op: 'write', key: 'a', value: 0 }, { tx: 't1', op: 'commit' },
    ]),
  },
  'postgres-write-skew-rc': {
    library: 'postgres',
    note: 'Two READ COMMITTED transactions each read a and b and set one of them to 0; both commit.',
    record: (rec, ctx) => mvcc(rec, ctx, [
      { tx: 't1', op: 'begin', level: 'rc' }, { tx: 't2', op: 'begin', level: 'rc' },
      { tx: 't1', op: 'read', key: 'a' }, { tx: 't2', op: 'read', key: 'a' }, { tx: 't1', op: 'read', key: 'b' }, { tx: 't2', op: 'read', key: 'b' },
      { tx: 't1', op: 'write', key: 'a', value: 0 }, { tx: 't2', op: 'write', key: 'b', value: 0 },
      { tx: 't1', op: 'commit' }, { tx: 't2', op: 'commit' },
    ]),
  },
  'postgres-row-lock-rc': {
    library: 'postgres',
    note: 'READ COMMITTED: t1 locks a with SELECT ... FOR UPDATE; t2\'s FOR UPDATE of a blocks; t1 sets a = 5 and commits; t2\'s FOR UPDATE returns 5.',
    record: (rec, ctx) => mvcc(rec, ctx, [
      { tx: 't1', op: 'begin', level: 'rc' }, { tx: 't2', op: 'begin', level: 'rc' },
      { tx: 't1', op: 'lock', key: 'a' }, { tx: 't2', op: 'lock', key: 'a', blocks: true },
      { tx: 't1', op: 'write', key: 'a', value: 5 }, { tx: 't1', op: 'commit' }, { tx: 't2', op: 'await' },
      { tx: 't2', op: 'commit' },
    ]),
  },
  'postgres-row-lock-rr': {
    library: 'postgres',
    note: 'REPEATABLE READ: t1 sets a = 7; t2 (snapshot taken by reading b) updates a and blocks on t1\'s row lock; t1 commits; t2 fails with 40001 and rolls back.',
    record: (rec, ctx) => mvcc(rec, ctx, [
      { tx: 't1', op: 'begin', level: 'rr' }, { tx: 't2', op: 'begin', level: 'rr' },
      { tx: 't1', op: 'write', key: 'a', value: 7 }, { tx: 't2', op: 'read', key: 'b' }, { tx: 't2', op: 'write', key: 'a', value: 9, blocks: true },
      { tx: 't1', op: 'commit' }, { tx: 't2', op: 'await', error: '40001' }, { tx: 't2', op: 'rollback' },
    ]),
  },
  'postgres-rr-update-conflict': {
    library: 'postgres',
    note: 'REPEATABLE READ: t1 reads a; t2 sets a = 5 and commits; t1\'s UPDATE of a fails with 40001 at once; t1 rolls back.',
    record: (rec, ctx) => mvcc(rec, ctx, [
      { tx: 't1', op: 'begin', level: 'rr' }, { tx: 't2', op: 'begin', level: 'rc' },
      { tx: 't1', op: 'read', key: 'a' }, { tx: 't2', op: 'write', key: 'a', value: 5 }, { tx: 't2', op: 'commit' },
      { tx: 't1', op: 'write', key: 'a', value: 6, error: '40001' }, { tx: 't1', op: 'rollback' },
    ]),
  },
  'postgres-deadlock': {
    library: 'postgres',
    note: 't1 locks a, t2 locks b (FOR UPDATE); t1 updates b and blocks, t2 updates a and blocks; t1\'s deadlock_timeout (1 s) finds the cycle: 40P01 to t1, whose locks are released at once, so t2\'s update returns before t1\'s ROLLBACK; t2 commits.',
    record: (rec, ctx) => mvcc(rec, ctx, [
      { tx: 't1', op: 'begin', level: 'rc' }, { tx: 't2', op: 'begin', level: 'rc' },
      { tx: 't1', op: 'lock', key: 'a' }, { tx: 't2', op: 'lock', key: 'b' },
      { tx: 't1', op: 'write', key: 'b', value: 3, blocks: true }, { tx: 't2', op: 'write', key: 'a', value: 4, blocks: true },
      { tx: 't1', op: 'await', error: '40P01' }, { tx: 't2', op: 'await' },
      { tx: 't1', op: 'rollback' }, { tx: 't2', op: 'commit' },
    ]),
  },
  'postgres-connections-and-drop': {
    library: 'postgres',
    note: 'max_connections as the server reports it; CREATE DATABASE in a transaction block, then with CONNECTION LIMIT 2, then again (42P04); sessions of a non-superuser connect until the limit; one closes and its backend exits; ALTER DATABASE raises the limit to 3; DROP DATABASE from the database itself and with sessions connected refused (55006), then WITH (FORCE); a connection to the dropped database (3D000).',
    record: (rec, ctx) => connectionsAndDrop(rec, ctx),
  },
  'postgres-ddl-lock-timeout': {
    library: 'postgres',
    note: 'r1 holds ACCESS SHARE in a transaction; ALTER TABLE (lock_timeout 1 s) waits; r2\'s SELECT queues behind it until the DDL\'s lock_timeout fires, and is then served.',
    record: (rec, ctx) => ddlQueue(rec, ctx, 'ddl-timeout'),
  },
  'postgres-ddl-gets-lock': {
    library: 'postgres',
    note: 'r1 holds ACCESS SHARE; ALTER TABLE in a transaction waits; r2 queues; r1 commits, the DDL gets its lock while r2 stays queued, the DDL commits, and r2 is served.',
    record: (rec, ctx) => ddlQueue(rec, ctx, 'ddl-gets-lock'),
  },
  'postgres-ddl-held': {
    library: 'postgres',
    note: 'r1 holds ACCESS SHARE; ALTER TABLE in a transaction waits; r2 (lock_timeout 1 s) queues; r1 commits and the DDL gets its lock; r2 stays blocked while the DDL holds it until r2\'s lock_timeout fires (55P03); then the DDL commits.',
    record: (rec, ctx) => ddlQueue(rec, ctx, 'ddl-held'),
  },
};

// ----- PostgreSQL helpers ---------------------------------------------------------------------------------------

/** @param {any} ctx @param {string} [db] @param {{user?: string, password?: string}} [as] */
const pg = (ctx, db, as = {}) => within(connect({ ...ctx.pg, database: db ?? ctx.db, ...(as.user ? { user: as.user, password: as.password ?? '' } : {}) }), 5000, 'connecting');
const LEVEL = { rc: 'READ COMMITTED', rr: 'REPEATABLE READ', ser: 'SERIALIZABLE' };

/** @param {any} conn */
async function resetKv(conn) {
  await conn.query('DROP TABLE IF EXISTS kv; CREATE TABLE kv(k text PRIMARY KEY, v int NOT NULL); INSERT INTO kv VALUES (\'a\', 1), (\'b\', 1);');
}

/** A pending query, watched without awaiting it: `res` is set (with the time it answered) when it answers. @param {Promise<any>} p */
function watch(p) {
  /** @type {{done: boolean, res: {r?: any, e?: any, t: number}|null, p: Promise<void>}} */
  const w = { done: false, res: null, p: Promise.resolve() };
  w.p = p.then((r) => { w.res = { r, t: now() }; w.done = true; }, (e) => { w.res = { e, t: now() }; w.done = true; });
  return w;
}

/**
 * Whether the backend `pid` is waiting for a lock: true once pg_locks shows it waiting, false once the query answers.
 * @param {any} observer a connection of its own @param {{done: boolean}} w @param {number} pid
 */
async function waitsForLock(observer, w, pid) {
  for (let i = 0; i < 150; i++) {
    if (w.done) return false;
    const r = await observer.query(`SELECT count(*) FROM pg_locks WHERE pid = ${pid} AND NOT granted`);
    if (Number(r.rows[0][0]) > 0) return true;
    await sleep(20);
  }
  throw new Refused('recording refused: a statement neither answered nor waited for a lock within 3 s');
}

const MVCC_REQUEST = { begin: 'postgres__begin', read: 'postgres__read', lock: 'postgres__lock-read', write: 'postgres__write', commit: 'postgres__commit', rollback: 'postgres__rollback' };
const MVCC_ERROR = { '40001': 'postgres__serialization-failure', '40P01': 'postgres__deadlock', '25P02': 'postgres__in-failed-tx' };

/**
 * Run two transactions' statements on a real server, step by step. A step states what PostgreSQL must do with it:
 * `blocks` (it waits for a lock; checked in pg_locks), `error` (the exact SQLSTATE), or neither (it answers at once
 * without an error); the recording is refused otherwise. A blocked statement's answer is recorded when it arrives;
 * an `await` step waits for it and checks its `error` the same way.
 * @param {Recorder} rec @param {any} ctx
 * @param {{tx: 't1'|'t2', op: 'begin'|'read'|'lock'|'write'|'commit'|'rollback'|'await', key?: string, value?: number, level?: 'rc'|'rr'|'ser', blocks?: boolean, error?: string}[]} steps
 */
async function mvcc(rec, ctx, steps) {
  const observer = await pg(ctx); await resetKv(observer);
  const c = { t1: await pg(ctx), t2: await pg(ctx) };
  /** @type {Record<string, number>} */
  const pid = {};
  for (const tx of /** @type {const} */ (['t1', 't2'])) pid[tx] = Number((await c[tx].query('SELECT pg_backend_pid()')).rows[0][0]);
  /** @type {Record<string, {s: any, w: any}>} */
  const pending = {};
  /** Record the answer of a step, checked against what the step says. @param {any} s @param {{r?: any, e?: any, t: number}} res @param {string|undefined} wantError */
  const answer = (s, res, wantError) => {
    if (res.e) {
      if (!(res.e instanceof PgError)) throw res.e;
      expect(res.e.code === wantError, `${s.tx} ${s.op}${s.key ? ` of ${s.key}` : ''} failed with SQLSTATE ${res.e.code} (${res.e.message}), expected ${wantError ?? 'no error'}`);
      const event = /** @type {Record<string, string>} */ (MVCC_ERROR)[res.e.code];
      expect(!!event, `SQLSTATE ${res.e.code} has no event in the library`);
      if (res.e.code === '40P01') rec.add('postgres__deadlock-check', { tx: s.tx }, justBefore(res.t));
      rec.add(event, { tx: s.tx }, res.t);
      rec.observed[`${s.tx}-${s.op}-error`] = res.e.code;
      return;
    }
    expect(!wantError, `${s.tx} ${s.op}${s.key ? ` of ${s.key}` : ''} succeeded, expected SQLSTATE ${wantError}`);
    if (s.op === 'read' || s.op === 'lock') rec.add('postgres__read-result', { tx: s.tx, key: s.key, value: Number(res.r.rows[0][0]) }, res.t);
    else if (s.op === 'write') rec.add('postgres__write-ok', { tx: s.tx }, res.t);
    else if (s.op === 'commit') rec.add('postgres__committed', { tx: s.tx }, res.t);
    else if (s.op === 'rollback') rec.add('postgres__rolled-back', { tx: s.tx }, res.t);
  };
  try {
    for (const s of steps) {
      if (s.op === 'await') {
        const p = pending[s.tx];
        expect(!!p, `${s.tx} has no blocked statement to wait for`);
        await within(p.w.p, 5000, `the answer to ${s.tx}'s blocked ${p.s.op}`);
        delete pending[s.tx];
        answer(p.s, p.w.res, s.error);
        continue;
      }
      expect(!pending[s.tx], `${s.tx} sends a statement while its previous one is blocked`);
      const sql = s.op === 'begin' ? `BEGIN ISOLATION LEVEL ${LEVEL[/** @type {'rc'|'rr'|'ser'} */ (s.level)]}`
        : s.op === 'read' ? `SELECT v FROM kv WHERE k = '${s.key}'`
          : s.op === 'lock' ? `SELECT v FROM kv WHERE k = '${s.key}' FOR UPDATE`
            : s.op === 'write' ? `UPDATE kv SET v = ${s.value} WHERE k = '${s.key}'`
              : s.op === 'commit' ? 'COMMIT' : 'ROLLBACK';
      rec.add(MVCC_REQUEST[s.op], { tx: s.tx, ...(s.level ? { level: s.level } : {}), ...(s.key ? { key: s.key } : {}), ...(s.value !== undefined ? { value: s.value } : {}) });
      const w = watch(c[s.tx].query(sql));
      const blocked = await waitsForLock(observer, w, pid[s.tx]);
      expect(blocked === !!s.blocks, `${s.tx} ${s.op}${s.key ? ` of ${s.key}` : ''} ${blocked ? 'waited for a lock' : 'answered at once'}, expected it to ${s.blocks ? 'wait' : 'answer at once'}`);
      rec.observed[`${s.tx}-${s.op}${s.key ?? ''}-blocked`] = blocked;
      if (blocked) { pending[s.tx] = { s, w }; continue; }
      await w.p;
      if (s.op !== 'begin') answer(s, /** @type {any} */ (w.res), s.error);
      else if (w.res?.e) throw w.res.e;
    }
    expect(!Object.keys(pending).length, `statements still blocked at the end: ${Object.keys(pending).join(', ')}`);
  } finally {
    c.t1.kill(); c.t2.kill(); observer.close();
  }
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
  /** Run a statement that must fail with exactly `code`. @param {Promise<any>} p @param {string} code @param {string} what */
  const mustFail = async (p, code, what) => {
    try { await p; } catch (e) { if (e instanceof PgError) { expect(e.code === code, `${what} failed with SQLSTATE ${e.code} (${e.message}), expected ${code}`); return e; } throw e; }
    throw new Refused(`recording refused: ${what} succeeded, expected SQLSTATE ${code}`);
  };
  /** @type {Record<string, any>} */
  const sessions = {};
  try {
    const maxConn = Number((await admin.query('SHOW max_connections')).rows[0][0]);
    rec.add('postgres__set-max-connections', { count: maxConn });
    rec.observed.maxConnections = maxConn;
    rec.add('postgres__create-db', { inTx: true, limit: 2 });
    await admin.query('BEGIN');
    await mustFail(admin.query(`CREATE DATABASE ${dbName} CONNECTION LIMIT 2`), '25001', 'CREATE DATABASE in a transaction block');
    await admin.query('ROLLBACK');
    rec.add('postgres__create-db-refused');
    rec.add('postgres__create-db', { inTx: false, limit: 2 }); await admin.query(`CREATE DATABASE ${dbName} CONNECTION LIMIT 2`); rec.add('postgres__db-created');
    rec.add('postgres__create-db', { inTx: false, limit: 2 });
    await mustFail(admin.query(`CREATE DATABASE ${dbName} CONNECTION LIMIT 2`), '42P04', 'CREATE DATABASE of an existing name');
    rec.add('postgres__db-exists');
    const as = { user: role, password };
    /** @param {string} conn @param {'ok'|'database'|'missing'} want */
    const tryConnect = async (conn, want) => {
      rec.add('postgres__connect', { conn, other: false });
      try { sessions[conn] = await pg(ctx, dbName, as); } catch (e) {
        if (!(e instanceof PgError)) throw e;
        if (e.code === '53300') {
          const scope = /too many connections for database/.test(e.message) ? 'database' : 'server';
          expect(want === scope, `${conn} was refused (${e.message}), expected ${want}`);
          rec.add('postgres__too-many-connections', { conn, scope });
        } else if (e.code === '3D000') { expect(want === 'missing', `${conn}: database missing, expected ${want}`); rec.add('postgres__db-missing', { conn }); } else throw e;
        return;
      }
      expect(want === 'ok', `${conn} connected, expected ${want}`);
      rec.add('postgres__connected', { conn });
    };
    await tryConnect('c1', 'ok'); await tryConnect('c2', 'ok'); await tryConnect('c3', 'database');
    const c1pid = Number((await sessions.c1.query('SELECT pg_backend_pid()')).rows[0][0]);
    rec.add('postgres__disconnect', { conn: 'c1', other: false }); sessions.c1.close(); delete sessions.c1;
    // The server ends a backend asynchronously: its slot is free once it has left pg_stat_activity.
    let exited = false;
    for (let i = 0; i < 100 && !exited; i++) {
      exited = Number((await admin.query(`SELECT count(*) FROM pg_stat_activity WHERE pid = ${c1pid}`)).rows[0][0]) === 0;
      if (!exited) await sleep(20);
    }
    expect(exited, 'the backend of the closed session c1 did not exit within 2 s');
    rec.add('postgres__backend-exited', { conn: 'c1', other: false });
    await tryConnect('c4', 'ok');
    rec.add('postgres__set-db-limit', { limit: 3 }); await admin.query(`ALTER DATABASE ${dbName} CONNECTION LIMIT 3`); rec.add('postgres__db-limit-set');
    await tryConnect('c5', 'ok');
    // DROP DATABASE from the database itself, by its owner (another user gets 42501 first): the owner's session is
    // a superuser's, which the database's connection limit does not count against itself.
    const own = await pg(ctx, dbName);
    sessions.own = own;
    rec.add('postgres__drop-db', { force: false, own: true });
    await mustFail(own.query(`DROP DATABASE ${dbName}`), '55006', 'DROP DATABASE of the open database');
    rec.add('postgres__db-in-use');
    rec.add('postgres__drop-db', { force: false, own: false });
    await mustFail(admin.query(`DROP DATABASE ${dbName}`), '55006', 'DROP DATABASE with sessions connected');
    rec.add('postgres__db-in-use');
    rec.add('postgres__drop-db', { force: true, own: false }); await admin.query(`DROP DATABASE ${dbName} WITH (FORCE)`); rec.add('postgres__db-dropped');
    await tryConnect('c6', 'missing');
  } finally {
    for (const s of Object.values(sessions)) s.kill();
    await admin.query(`DROP DATABASE IF EXISTS ${dbName} WITH (FORCE)`).catch(() => {});
    await admin.query(`DROP ROLE IF EXISTS ${role}`).catch(() => {});
    admin.close();
  }
}

/** @param {Recorder} rec @param {any} ctx @param {'ddl-timeout'|'ddl-gets-lock'|'ddl-held'} mode */
async function ddlQueue(rec, ctx, mode) {
  const observer = await pg(ctx);
  await observer.query('DROP TABLE IF EXISTS ddl_t; CREATE TABLE ddl_t(x int); INSERT INTO ddl_t VALUES (1);');
  const r1 = await pg(ctx), d = await pg(ctx), r2 = await pg(ctx);
  const pidOf = async (/** @type {any} */ c) => Number((await c.query('SELECT pg_backend_pid()')).rows[0][0]);
  const dPid = await pidOf(d), r2Pid = await pidOf(r2);
  const waiting = async (/** @type {number} */ p) => Number((await observer.query(`SELECT count(*) FROM pg_locks WHERE pid = ${p} AND NOT granted`)).rows[0][0]) > 0;
  try {
    rec.add('postgres__lock-share', { who: 'r1' }); await r1.query('BEGIN; SELECT * FROM ddl_t'); rec.add('postgres__share-granted', { who: 'r1' });
    await d.query(mode === 'ddl-timeout' ? 'SET lock_timeout = \'1s\'' : 'SET lock_timeout = \'10s\'');
    await r2.query(mode === 'ddl-held' ? 'SET lock_timeout = \'1s\'' : 'SET lock_timeout = \'10s\'');
    rec.add('postgres__lock-exclusive', { who: 'd' });
    const ddl = watch(d.query(mode === 'ddl-timeout' ? 'ALTER TABLE ddl_t ADD COLUMN y int' : 'BEGIN; ALTER TABLE ddl_t ADD COLUMN y int'));
    expect(await waitsForLock(observer, ddl, dPid), 'ALTER TABLE did not wait behind the reader');
    rec.add('postgres__lock-share', { who: 'r2' });
    const read2 = watch(r2.query('BEGIN; SELECT * FROM ddl_t'));
    expect(await waitsForLock(observer, read2, r2Pid), 'r2\'s SELECT did not queue behind the waiting ALTER TABLE');
    rec.observed.r2BlockedBehindDdl = true;
    if (mode === 'ddl-timeout') {
      await within(ddl.p, 5000, 'the DDL timing out');
      const e = ddl.res?.e;
      expect(e instanceof PgError && e.code === '55P03', `the DDL's wait ended with ${e?.code ?? 'success'}, expected SQLSTATE 55P03`);
      rec.add('postgres__lock-timer', { who: 'd' }, justBefore(/** @type {any} */ (ddl.res).t)); rec.add('postgres__lock-timeout', { who: 'd' }, /** @type {any} */ (ddl.res).t);
      await within(read2.p, 5000, 'r2 being served');
      expect(!read2.res?.e, `r2 failed: ${read2.res?.e?.message}`);
      rec.add('postgres__share-granted', { who: 'r2' }, /** @type {any} */ (read2.res).t);
      rec.add('postgres__release', { who: 'r1' }); await r1.query('COMMIT'); rec.add('postgres__released', { who: 'r1' });
      rec.add('postgres__release', { who: 'r2' }); await r2.query('COMMIT'); rec.add('postgres__released', { who: 'r2' });
      return;
    }
    rec.add('postgres__release', { who: 'r1' }); await r1.query('COMMIT'); rec.add('postgres__released', { who: 'r1' });
    await within(ddl.p, 5000, 'the DDL getting its lock');
    expect(!ddl.res?.e, `the DDL failed: ${ddl.res?.e?.message}`);
    const granted = /** @type {any} */ (ddl.res).t;
    rec.add('postgres__exclusive-granted', { who: 'd' }, granted);
    expect(!read2.done && await waiting(r2Pid), 'r2 was served as soon as the DDL had its lock');
    rec.observed.r2StillBlockedWhileDdlHolds = true;
    if (mode === 'ddl-held') {
      await within(read2.p, 5000, 'r2\'s lock_timeout');
      const e = read2.res?.e;
      expect(e instanceof PgError && e.code === '55P03', `r2's wait ended with ${e?.code ?? 'success'}, expected SQLSTATE 55P03`);
      const at = /** @type {any} */ (read2.res).t;
      expect(at > granted, 'r2 timed out before the DDL had its lock');
      rec.observed.r2WaitedWhileDdlHeldMs = Math.round(at - granted);
      rec.add('postgres__lock-timer', { who: 'r2' }, justBefore(at)); rec.add('postgres__lock-timeout', { who: 'r2' }, at);
      rec.add('postgres__release', { who: 'd' }); await d.query('COMMIT'); rec.add('postgres__released', { who: 'd' });
      await r2.query('ROLLBACK');
      return;
    }
    rec.add('postgres__release', { who: 'd' }); await d.query('COMMIT'); rec.add('postgres__released', { who: 'd' });
    await within(read2.p, 5000, 'r2 being served');
    expect(!read2.res?.e, `r2 failed: ${read2.res?.e?.message}`);
    rec.add('postgres__share-granted', { who: 'r2' }, /** @type {any} */ (read2.res).t);
    rec.add('postgres__release', { who: 'r2' }); await r2.query('COMMIT'); rec.add('postgres__released', { who: 'r2' });
  } finally {
    r1.kill(); d.kill(); r2.kill(); observer.close();
  }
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

/** Point the check specification's replays claim of a trace at the trace's new digest. @param {string} name @param {string} digest */
function updateDigest(name, digest) {
  const spec = path.join(LIBRARIES, TRACES[name].library, 'spec.jsonc');
  const text = fs.readFileSync(spec, 'utf8');
  const re = new RegExp(`("file": "fidelity/${name}\\.jsonl", "digest": ")sha256:[0-9a-f]+(")`);
  if (!re.test(text)) return false;
  fs.writeFileSync(spec, text.replace(re, `$1${digest}$2`));
  return true;
}

/** The replays claims of a check model: trace, machines, and the negatives that enable library faults. @param {any} model */
function replaysClaims(model) {
  return (model.byKind.claim ?? []).filter((c) => c.data.evaluate?.method === 'replays').map((c) => {
    const ev = c.data.evaluate;
    const file = String(ev.trace?.file ?? '');
    return { id: c.id, name: path.basename(file, '.jsonl'), behaviors: ev.behaviors ?? [], variants: (ev.negatives ?? []).filter((n) => Array.isArray(n.faults)).map((n) => n.faults) };
  });
}

/**
 * @param {any} model @param {string} library @param {string[]} behaviors @param {string} name @param {string[]} faults
 * @returns {{name: string, missing?: boolean, malformed?: string[], digest?: string, rows?: number, verdict?: string, divergence?: {kind: string, row: number, explanation: string}}}
 */
function replay(model, library, behaviors, name, faults) {
  const file = path.join(LIBRARIES, library, 'fidelity', `${name}.jsonl`);
  if (!fs.existsSync(file)) return { name, missing: true };
  const text = fs.readFileSync(file, 'utf8');
  const parsed = parseRecordedTrace(text);
  if (parsed.problems.length) return { name, malformed: parsed.problems };
  const r = replayRecordedTrace(model, { behaviors }, parsed.rows, { untimed: true, faults });
  return {
    name, digest: traceDigest(text), rows: parsed.rows.length,
    verdict: r.first ? 'diverges' : 'replays',
    ...(r.first ? { divergence: { kind: r.first.kind, row: r.first.stepIndex, explanation: r.first.explanation } } : {}),
  };
}

async function main() {
  const { values } = parseArgs({ options: { engine: { type: 'string', default: 'all' }, record: { type: 'boolean' }, only: { type: 'string' }, 'pg-url': { type: 'string' }, json: { type: 'boolean' } } });
  const engines = values.engine === 'all' ? ['sqlite', 'postgres'] : [String(values.engine)];
  if (!engines.every((e) => e === 'sqlite' || e === 'postgres')) { console.error('--engine is sqlite, postgres or all'); process.exit(2); }
  if (values.only && !TRACES[values.only]) { console.error(`--only: no trace "${values.only}"`); process.exit(2); }
  const limit = Number(process.env.EXEGRA_FIDELITY_TIMEOUT_S ?? 120);
  const killer = setTimeout(() => { console.error(`library-fidelity: stopped after ${limit} s`); process.exit(1); }, limit * 1000);
  killer.unref();

  /** @type {any} */
  const report = { recorded: [], replays: [], wrong: [], failures: [] };
  if (values.record) {
    for (const engine of engines) {
      const names = Object.keys(TRACES).filter((n) => TRACES[n].library === engine && (!values.only || n === values.only));
      if (!names.length) continue;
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
      const metaFile = path.join(LIBRARIES, engine, 'fidelity', 'recorded.json');
      const old = fs.existsSync(metaFile) ? JSON.parse(fs.readFileSync(metaFile, 'utf8')) : { traces: {} };
      /** @type {Record<string, any>} */
      const meta = { engine, version: engine === 'sqlite' ? process.versions.sqlite : ctx.serverVersion, node: process.version, traces: values.only ? old.traces ?? {} : {} };
      try {
        for (const name of names) {
          const t = TRACES[name];
          const rec = new Recorder();
          try { await t.record(rec, ctx); } catch (e) {
            if (!(e instanceof Refused)) throw e;
            report.failures.push(`${name}: ${e.message}`);
            continue;
          }
          const text = rec.text();
          fs.mkdirSync(path.dirname(traceFile(name)), { recursive: true });
          fs.writeFileSync(traceFile(name), text);
          const digest = traceDigest(text);
          if (!updateDigest(name, digest)) report.failures.push(`${name}: no replays claim of libraries/${engine}/spec.jsonc names fidelity/${name}.jsonl, so its digest was not updated`);
          meta.traces[name] = { note: t.note, rows: rec.rows.length, digest, observed: rec.observed };
          report.recorded.push({ name, rows: rec.rows.length, observed: rec.observed });
        }
      } finally {
        if (admin) { await admin.query(`DROP DATABASE IF EXISTS ${ctx.db} WITH (FORCE)`).catch(() => {}); admin.close(); }
      }
      meta.traces = Object.fromEntries(Object.entries(meta.traces).sort(([a], [b]) => a.localeCompare(b)));
      fs.writeFileSync(metaFile, `${JSON.stringify(meta, null, 2)}\n`);
    }
  }

  for (const engine of engines) {
    const model = await checkModel(engine);
    const claims = replaysClaims(model);
    for (const name of Object.keys(TRACES).filter((n) => TRACES[n].library === engine)) {
      if (!claims.some((c) => c.name === name)) report.failures.push(`${name}: no replays claim of libraries/${engine}/spec.jsonc replays it`);
    }
    for (const c of claims) {
      const r = replay(model, engine, c.behaviors, c.name, []);
      report.replays.push({ claim: c.id, ...r });
      if (r.verdict !== 'replays') report.failures.push(`${c.name}: expected to replay through ${c.behaviors.join(', ')}, got ${r.verdict ?? (r.missing ? 'no trace (run with --record)' : 'a malformed trace')}${r.divergence ? ` (${r.divergence.kind} at row ${r.divergence.row}: ${r.divergence.explanation})` : ''}`);
      if (!c.variants.length) report.failures.push(`${c.id}: no wrong variant (a negative with library faults) for ${c.name}`);
      for (const faults of c.variants) {
        const v = replay(model, engine, c.behaviors, c.name, faults);
        report.wrong.push({ claim: c.id, variant: faults.join(' + '), ...v });
        if (v.verdict !== 'diverges') report.failures.push(`${c.name}: the wrong variant ${faults.join(' + ')} should diverge, got ${v.verdict ?? 'no trace'}`);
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
