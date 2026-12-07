// Real engines for the SQL of docs/store-sql.md: node:sqlite (the SQLite built into Node) and a PostgreSQL server
// through tools/pg-wire.js. Each opens a scratch database (a file in the temporary directory; a database created
// with the C collation and dropped afterwards), creates the specification's tables, seeds a world state, runs
// lowered statements with their parameters bound as a driver binds them, reads the tables back, and records what the
// engine itself reports of each statement it ran:
//
//   - SQLite: one line per statement, `<sql>;`, the text sqlite3_expanded_sql gives for the statement (its
//     parameters written in), which is what a trace callback (sqlite3_trace_v2, SQLITE_TRACE_STMT) or the shell's
//     .trace --expanded prints: node:sqlite exposes the statement's expandedSQL but no trace hook;
//   - PostgreSQL: the server's own log_statement messages, received on the session (log_statement = 'all' and
//     client_min_messages = 'log' set for the session only, never server-wide) and written as the server's log
//     writes them with its log_line_prefix '%m [%p] ': `LOG:  execute <unnamed>: ...` and `DETAIL:  Parameters: ...`.
//
// Used by tools/store-sql-differential.js, tools/sql-capture.js and their tests.

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { connect, parsePgUrl } from './pg-wire.js';
import { createTables, bindValue, plainOfCore, TENANT_COLUMN, ident } from '../src/core/store-sql.js';

export const DEFAULT_PG_URL = 'postgres://strata:strata@127.0.0.1:55432/strata?sslmode=disable';

/** @typedef {import('../src/core/store-sql.js').Dialect} Dialect */
/** @typedef {{sql: string, params: import('../src/core/store-sql.js').Param[]}} Lowered */
/** @typedef {{dialect: Dialect, run: (l: Lowered) => Promise<{rows: any[][], changes: number}>, exec: (sql: string) => Promise<void>, startCapture: () => Promise<void>, capture: () => string, close: () => Promise<void>}} Engine */

/** A statement with no parameters. @param {string} sql @returns {Lowered} */
export const plain = (sql) => ({ sql, params: [] });

/** A scratch SQLite database. @returns {Promise<Engine>} */
export async function openSqlite() {
  const { DatabaseSync } = await import('node:sqlite');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-store-sql-'));
  const db = new DatabaseSync(path.join(dir, 'store.db'));
  db.exec('PRAGMA journal_mode=WAL; PRAGMA foreign_keys=ON;');
  let capturing = false;
  /** @type {string[]} */
  const lines = [];
  return {
    dialect: 'sqlite',
    async run(l) {
      const st = db.prepare(l.sql);
      st.setReturnArrays(true);
      const vals = l.params.map((p) => bindValue(p, 'sqlite'));
      let rows = [], changes = 0;
      try {
        if (/^\s*(SELECT|WITH)/i.test(l.sql)) rows = st.all(...vals);
        else changes = Number(st.run(...vals).changes);
      } finally {
        if (capturing) lines.push(`${st.expandedSQL};`);
      }
      return { rows, changes };
    },
    async exec(sql) { db.exec(sql); },
    async startCapture() { capturing = true; },
    capture() { return lines.length ? `${lines.join('\n')}\n` : ''; },
    async close() { db.close(); fs.rmSync(dir, { recursive: true, force: true }); },
  };
}

/** The time as log_line_prefix %m writes it. @param {Date} d */
const pgTime = (d) => `${d.toISOString().replace('T', ' ').replace('Z', '')} UTC`;

/** A scratch PostgreSQL database with the C collation, dropped on close. @param {string} [url] @returns {Promise<Engine>} */
export async function openPostgres(url = process.env.EXEGRA_FIDELITY_PG_URL ?? DEFAULT_PG_URL) {
  const p = parsePgUrl(url);
  const admin = await connect(p);
  const name = `exegra_store_sql_${process.pid}_${Date.now() % 100000}`;
  await admin.query(`CREATE DATABASE ${name} TEMPLATE template0 ENCODING 'UTF8' LC_COLLATE 'C' LC_CTYPE 'C'`);
  /** @type {string[]} */
  const lines = [];
  let pid = 0;
  /** @type {any} */
  const opts = {
    ...p, database: name,
    onNotice: (/** @type {Record<string, string>} */ f) => {
      if (f.S !== 'LOG' && f.V !== 'LOG') return;
      const prefix = `${pgTime(new Date())} [${pid}] `;
      // A multi-line message continues on lines of its own, each indented by a tab, as the server's stderr log writes it.
      lines.push(`${prefix}LOG:  ${String(f.M).replace(/\n/g, '\n\t')}`);
      if (f.D) lines.push(`${prefix}DETAIL:  ${String(f.D).replace(/\n/g, '\n\t')}`);
    },
  };
  const conn = await connect(opts);
  pid = Number((await conn.query('SELECT pg_backend_pid()')).rows[0][0]);
  return {
    dialect: 'postgres',
    async run(l) {
      const r = await conn.execute(l.sql, l.params.map((x) => /** @type {string|null} */ (bindValue(x, 'postgres'))));
      const m = /^(?:INSERT \d+|UPDATE|DELETE|SELECT) (\d+)$/.exec(r.tag);
      return { rows: r.rows, changes: m ? Number(m[1]) : 0 };
    },
    async exec(sql) { await conn.query(sql); },
    async startCapture() {
      await conn.query("SET client_min_messages = 'log'");
      await conn.query("SET log_statement = 'all'");
    },
    capture() { return lines.length ? `${lines.join('\n')}\n` : ''; },
    async close() {
      conn.close();
      await admin.query(`DROP DATABASE IF EXISTS ${name} WITH (FORCE)`).catch(() => {});
      admin.close();
    },
  };
}

/** @param {Dialect} dialect @param {string} [pgUrl] */
export const openEngine = (dialect, pgUrl) => (dialect === 'sqlite' ? openSqlite() : openPostgres(pgUrl));

/**
 * Create the tables and insert the rows of a store (the step's JSON) in one transaction (references are checked at
 * its commit).
 * @param {Engine} e @param {{tables: Map<string, any>}} schema @param {any[]} store
 */
export async function seed(e, schema, store) {
  for (const s of createTables(schema, e.dialect)) await e.exec(s);
  await e.exec('BEGIN');
  for (const r of store) {
    const t = schema.tables.get(r.record);
    if (!t) continue;
    const vals = new Map(r.values);
    const cols = [...(t.tenant ? [TENANT_COLUMN] : []), ...t.columns.map((/** @type {any} */ c) => c.name)];
    const params = [...(t.tenant ? [{ value: r.tenant, kind: 'text' }] : []), ...t.columns.map((/** @type {any} */ c) => ({ value: plainOfCore(c, vals.get(c.field)), kind: c.kind }))];
    const marks = params.map((_, i) => (e.dialect === 'postgres' ? `$${i + 1}` : '?'));
    await e.run({ sql: `INSERT INTO ${ident(t.name)} (${cols.map(ident).join(', ')}) VALUES (${marks.join(', ')})`, params: /** @type {any} */ (params) });
  }
  await e.exec('COMMIT');
}

/**
 * A value as one canonical text, whatever engine or core gave it: integers and numbers as their shortest decimal,
 * booleans as true or false, null as null.
 * @param {any} v @param {string} kind
 */
export function canon(v, kind) {
  if (v === null || v === undefined) return null;
  if (kind === 'bool') return v === true || v === 1 || v === 1n || v === 't' || v === 'true' || v === '1' ? 'true' : 'false';
  if (kind === 'int' || kind === 'num') {
    const s = String(v);
    if (/^-?\d+$/.test(s)) return BigInt(s).toString();
    const m = /^(-?\d+)\/(\d+)$/.exec(s);
    if (m) return String(Number(m[1]) / Number(m[2]));
    return String(Number(s));
  }
  return String(v);
}

/** Every row of every table, canonical, as `record[tenant] field=value ...` lines, sorted. @param {Engine} e @param {{tables: Map<string, any>}} schema */
export async function dumpTables(e, schema) {
  /** @type {string[]} */
  const out = [];
  for (const t of schema.tables.values()) {
    const cols = [...(t.tenant ? [TENANT_COLUMN] : []), ...t.columns.map((/** @type {any} */ c) => c.name)];
    const { rows } = await e.run({ sql: `SELECT ${cols.map(ident).join(', ')} FROM ${ident(t.name)}`, params: [] });
    for (const row of rows) {
      const off = t.tenant ? 1 : 0;
      out.push(`${t.record}[${t.tenant ? row[0] : ''}] ${t.columns.map((/** @type {any} */ c, i) => `${c.field}=${JSON.stringify(canon(row[i + off], c.kind))}`).join(' ')}`);
    }
  }
  return out.sort();
}

/** The rows of a store (the step's JSON) in dumpTables' form. @param {{tables: Map<string, any>}} schema @param {any[]} store */
export function storeLines(schema, store) {
  return store.filter((r) => schema.tables.has(r.record)).map((r) => {
    const t = schema.tables.get(r.record);
    const vals = new Map(r.values);
    return `${t.record}[${t.tenant ? r.tenant : ''}] ${t.columns.map((/** @type {any} */ c) => `${c.field}=${JSON.stringify(canon(plainOfCore(c, vals.get(c.field)), c.kind))}`).join(' ')}`;
  }).sort();
}
