// What the database does with a request's statements (docs/store-sql.md, "Statements as model events"): the
// statements of one or two simulated requests (src/core/request-sql.js) are sent, in an interleaving, as events of
// the model library the specification imports for the backend (libraries/postgres: postgres__mvcc;
// libraries/sqlite: sqlite__writer-lock and sqlite__wal), the library's machines run on the engine like any of the
// importer's own, and what they emit back (a read's result, a write's acknowledgement, a commit, a serialization
// failure, a deadlock, SQLITE_BUSY, a grant of the write lock) or do not emit (a lock wait) is the reaction shown
// beside each statement. Nothing of the database is interpreted here: the mapping only translates statements to the
// library's events and its events back to words.
//
// The libraries are abstract (docs/model-libraries.md): PostgreSQL's MVCC machine has two transactions and two rows
// (keys a and b), SQLite's machines a write lock with waiters and one read transaction over a commit counter. The
// mapping states what it cannot carry: rows beyond the two the model holds, statements inside a SQLite write
// transaction (the library models the lock, not the statement), a second SQLite read transaction, a SQLite rollback.

import { engineInput, initEngine, runEngine } from './engine.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./request-sql.js').Statement} Statement */
/**
 * @typedef {{label: string, statements: Statement[], wraps: boolean, isolation: string|null}} ModelRequest
 * @typedef {{request: number, n: number, sql: string, operation: string, events: string[], reaction: string[], outcome: 'answered'|'waits'|'failed'|'not-modeled'|'sent'}} Reaction
 */

/** @param {any} v @returns {any[]} */
const list = (v) => (Array.isArray(v) ? v : []);

/** The import of a library for a backend: its namespace (the alias, or the library id) and the import's id. @param {Model} model @param {'sqlite'|'postgres'} backend */
export function libraryImport(model, backend) {
  const imp = (model.byKind.import ?? []).find((e) => e.data.library === backend);
  if (!imp) return null;
  return { id: imp.id, library: backend, namespace: typeof imp.data.as === 'string' ? imp.data.as : backend };
}

const LEVEL = /** @type {Record<string, string>} */ ({ 'read-committed': 'rc', 'repeatable-read': 'rr', serializable: 'ser' });
const LEVEL_TEXT = /** @type {Record<string, string>} */ ({ rc: 'read committed', rr: 'repeatable read', ser: 'serializable' });

/** Run the library's machines on a list of input steps; the trace. @param {Model} model @param {string} ns @param {string[]} behaviors @param {{at: number, event: string, payload?: any}[]} steps */
function runSteps(model, ns, behaviors, steps) {
  const sid = (model.byKind.scenario ?? []).find((s) => s.id.startsWith(`${ns}__`))?.id;
  if (!sid) throw new Error(`the model has no scenario of the library instance ${ns} to run its machines in`);
  const s = /** @type {any} */ (model.entities.get(sid));
  const entities = new Map(model.entities);
  entities.set(sid, { ...s, data: { ...s.data, behaviors, steps, faults: [] } });
  const shadow = /** @type {Model} */ (Object.assign(Object.create(Object.getPrototypeOf(model)), model, { entities }));
  return runEngine(engineInput(shadow, sid, []));
}

/**
 * The reactions of the library's model to the statements of one or two requests.
 * @param {Model} model @param {'sqlite'|'postgres'} backend @param {ModelRequest[]} requests
 * @param {{schedule?: number[]}} [opts] schedule: which request (1 or 2) sends its next statement, in turn; by default
 *   one request runs alone and two alternate, statement by statement, the first beginning
 */
export function databaseReactions(model, backend, requests, opts = {}) {
  const imp = libraryImport(model, backend);
  if (!imp) return null;
  initEngine();
  const ns = imp.namespace;
  const ev = (/** @type {string} */ e) => `${ns}__${e}`;
  const un = (/** @type {string} */ e) => e.slice(ns.length + 2);
  const pg = backend === 'postgres';
  const behaviors = pg ? [ev('mvcc')] : [ev('writer-lock'), ev('wal')];

  // PostgreSQL: the two rows the model holds. Rows both requests touch come first, written ones before read ones,
  // then rows written, then the rest, each in the order they first appear.
  /** @type {Map<string, string>} */
  const keys = new Map();
  if (pg) {
    /** @type {Map<string, {first: number, by: Set<number>, written: boolean}>} */
    const seen = new Map();
    let order = 0;
    requests.forEach((r, ri) => { for (const s of r.statements) for (const row of s.rows) { const x = seen.get(row) ?? { first: order++, by: new Set(), written: false }; x.by.add(ri); x.written ||= s.write === true; seen.set(row, x); } });
    const score = (/** @type {any} */ x) => (x.by.size > 1 ? 4 : 0) + (x.written ? 2 : 0);
    [...seen.entries()].sort(([, a], [, b]) => score(b) - score(a) || a.first - b.first).slice(0, 2).forEach(([row], i) => keys.set(row, i === 0 ? 'a' : 'b'));
  }
  const keyText = (/** @type {string} */ k) => [...keys.entries()].find(([, v]) => v === k)?.[0] ?? k;

  /** @type {{at: number, event: string, payload?: any}[]} */
  const steps = [];
  /** @type {Reaction[]} */
  const reactions = [];
  const st = requests.map((r, i) => ({
    i: 0, name: pg ? `t${i + 1}` : `r${i + 1}`, pending: 0, waiting: /** @type {Reaction|null} */ (null), failed: false, done: false,
    implicit: pg && !r.wraps, began: false, writes: 0, inWrite: false, reader: false, readerUsed: false,
  }));
  let readerOwner = -1;
  const valueText = (/** @type {number} */ v) => (v === 1 ? "the world state's version" : `request ${Math.floor(v / 100)}'s write`);
  let tick = 0;

  /** Send events at the next tick and read what the model emitted at it. @param {{event: string, payload?: any}[]} evs */
  const send = (evs) => {
    const at = tick++;
    for (const e of evs) steps.push({ at, event: ev(e.event), ...(e.payload ? { payload: e.payload } : {}) });
    const trace = runSteps(model, ns, behaviors, steps);
    const here = list(trace.steps).filter((s) => s.time === at);
    return {
      emitted: here.flatMap((s) => list(s.fired).flatMap((f) => list(f.emitted))).map((e) => ({ event: un(e.event), payload: e.payload ?? {} })),
      sets: here.flatMap((s) => list(s.fired).flatMap((f) => list(f.sets))),
    };
  };
  /** Words for an answer of the model. @param {{event: string, payload: any}} e */
  const answerText = (e) => {
    switch (e.event) {
      case 'read-result': return pg ? `reads ${keyText(e.payload.key)} (model row ${e.payload.key}): ${valueText(e.payload.value)}` : `reads a snapshot with ${e.payload.rows} commit${e.payload.rows === 1 ? '' : 's'} in it`;
      case 'write-ok': return 'the write is done; the row is locked until the transaction ends';
      case 'committed': return 'committed';
      case 'rolled-back': return 'rolled back';
      case 'serialization-failure': return 'fails with SQLSTATE 40001 (could not serialize access)';
      case 'deadlock': return 'fails with SQLSTATE 40P01 (deadlock detected); its locks are released';
      case 'in-failed-tx': return 'fails with SQLSTATE 25P02 (the transaction is aborted)';
      case 'write-granted': return 'gets the database write lock';
      case 'busy': return 'fails with SQLITE_BUSY';
      case 'busy-snapshot': return 'fails with SQLITE_BUSY_SNAPSHOT';
      default: return e.event;
    }
  };
  const FAIL = new Set(['serialization-failure', 'deadlock', 'in-failed-tx', 'busy', 'busy-snapshot']);
  /**
   * Give each emitted answer to the request it answers: to the statement just sent (`rx`, of request `self`), or
   * to the statement another request is waiting on, said to come `via` what happened.
   * @param {{emitted: any[], sets: any[]}} res @param {number} self @param {Reaction|null} rx @param {string} via
   */
  const attribute = (res, self, rx, via) => {
    for (const e of res.emitted) {
      const who = pg ? st.findIndex((s) => s.name === e.payload.tx) : e.payload.conn ? st.findIndex((s) => s.name === e.payload.conn) : readerOwner >= 0 ? readerOwner : self;
      if (who < 0) continue;
      const s = st[who];
      const target = who === self ? rx : s.waiting;
      if (!target) continue;
      const text = answerText(e);
      target.reaction.push(who === self ? text : `then, ${via}: ${text}`);
      if (e.event === 'write-granted' && !pg) s.inWrite = true;
      if (who !== self) { s.pending = Math.max(0, s.pending - 1); if (!s.pending) { target.outcome = FAIL.has(e.event) ? 'failed' : 'answered'; s.waiting = null; } }
      else s.pending = Math.max(0, s.pending - 1);
      if (FAIL.has(e.event)) { s.failed = true; s.pending = 0; s.waiting = null; target.outcome = 'failed'; }
    }
    for (const x of res.sets) {
      if (pg && /^snap[12]$/.test(x.variable) && x.after === true) {
        const who = Number(x.variable.slice(4)) - 1;
        (who === self ? rx : st[who].waiting ?? rx)?.reaction.push(`request ${who + 1} takes its snapshot here`);
      }
    }
  };

  /** One statement of request `ri`: its events, then the reaction. @param {number} ri */
  const advance = (ri) => {
    const r = requests[ri], s = st[ri];
    const stmt = r.statements[s.i++];
    /** @type {Reaction} */
    const rx = { request: ri + 1, n: stmt.n, sql: stmt.sql, operation: stmt.operation, events: [], reaction: [], outcome: 'sent' };
    reactions.push(rx);
    /** @type {{event: string, payload?: any}[]} */
    const evs = [];
    let expect = 0;
    if (pg) {
      if (s.implicit && !s.began) { evs.push({ event: 'begin', payload: { tx: s.name, level: 'rc' } }); s.began = true; rx.reaction.push('no transaction: each statement commits on its own (modeled as one read-committed transaction, which reads alike)'); }
      if (stmt.kind === 'begin') { const level = LEVEL[r.isolation ?? ''] ?? 'rc'; evs.push({ event: 'begin', payload: { tx: s.name, level } }); s.began = true; rx.reaction.push(`transaction ${s.name} begins at ${LEVEL_TEXT[level]}${level === 'rc' ? '; each statement takes its own snapshot' : '; its snapshot is taken at its first statement, not here'}`); }
      else if (stmt.kind === 'commit' || stmt.kind === 'rollback') { evs.push({ event: stmt.kind, payload: { tx: s.name } }); expect = 1; }
      else {
        const mapped = stmt.rows.filter((row) => keys.has(row));
        const skipped = stmt.rows.filter((row) => !keys.has(row));
        for (const row of mapped) {
          const key = keys.get(row);
          if (stmt.write) evs.push({ event: 'write', payload: { tx: s.name, key, value: (ri + 1) * 100 + ++s.writes } });
          else evs.push({ event: stmt.lock ? 'lock-read' : 'read', payload: { tx: s.name, key } });
          expect++;
        }
        if (stmt.write && (stmt.kind === 'insert' || stmt.kind === 'upsert') && mapped.length) rx.reaction.push('modeled as an update of the row: the model has no unique index, so two inserts of one key wait alike but end differently on the engine (23505)');
        if (skipped.length) rx.reaction.push(`not modeled: ${skipped.join(', ')} (the model holds two rows)`);
        if (!stmt.rows.length) rx.reaction.push('reads no row');
      }
    } else {
      const writeTx = stmt.kind === 'begin' && /IMMEDIATE/.test(stmt.sql);
      if (stmt.kind === 'begin' && writeTx) { evs.push({ event: 'begin-write', payload: { conn: s.name } }); expect = 1; }
      else if (stmt.kind === 'begin') { s.reader = true; rx.reaction.push('a read transaction; its snapshot is taken at its first read'); }
      else if (stmt.kind === 'commit' && s.inWrite) { evs.push({ event: 'commit', payload: { conn: s.name } }); expect = 1; s.inWrite = false; }
      else if ((stmt.kind === 'commit' || stmt.kind === 'rollback') && s.reader) { if (readerOwner === ri) { evs.push({ event: 'read-end' }); readerOwner = -1; } rx.reaction.push('the read transaction ends'); s.reader = false; }
      else if (stmt.kind === 'rollback') rx.reaction.push('not modeled: the library has no rollback of a write transaction');
      else if (s.inWrite) rx.reaction.push('runs under the database write lock (the library models the lock, not the statement)');
      else if (stmt.kind === 'select') {
        if (readerOwner === -1 || readerOwner === ri) {
          if (s.reader && readerOwner === -1) { evs.push({ event: 'read-begin' }); readerOwner = ri; }
          else evs.push({ event: 'read' });
          expect = 1;
        } else rx.reaction.push('not modeled: the library models one read transaction');
      } else rx.reaction.push('not modeled: a write outside a write transaction');
    }
    rx.events = evs.map((e) => `${ev(e.event)}${e.payload ? ` ${JSON.stringify(e.payload)}` : ''}`);
    if (!evs.length) { if (rx.outcome === 'sent') rx.outcome = rx.reaction.some((x) => x.startsWith('not modeled')) ? 'not-modeled' : 'answered'; return; }
    s.pending = expect;
    const res = send(evs);
    attribute(res, ri, rx, `at request ${ri + 1}'s ${stmt.sql.split(' ')[0]}`);
    if (s.pending > 0 && !s.failed) { s.waiting = rx; rx.outcome = 'waits'; rx.reaction.push(pg ? 'waits for a row lock another transaction holds' : 'waits for the write lock another connection holds (its busy handler retries)'); }
    else if (rx.outcome === 'sent') rx.outcome = 'answered';
    if (pg && s.implicit && s.i === r.statements.length && !s.failed && !s.pending) send([{ event: 'commit', payload: { tx: s.name } }]);
    // SQLite: a commit frees the lock without handing it over; each waiter's busy handler retries, and the first
    // retry that finds it free gets it.
    if (!pg && stmt.kind === 'commit') for (const [wi, w] of st.entries()) if (w.waiting && wi !== ri) attribute(send([{ event: 'busy-retry', payload: { conn: w.name } }]), -1, null, `after request ${ri + 1}'s COMMIT, when its busy handler retries`);
  };

  const finished = (/** @type {number} */ i) => st[i].failed || st[i].i >= requests[i].statements.length;
  const schedule = [...(opts.schedule ?? [])];
  let turn = 0;
  for (let guard = 0; guard < 1000; guard++) {
    // A failed request's transaction is over on the engine; the application rolls back (PostgreSQL) and stops.
    for (const [i, s] of st.entries()) {
      if (s.failed && !s.done) {
        s.done = true;
        if (pg && s.i < requests[i].statements.length) {
          reactions.push({ request: i + 1, n: 0, sql: 'ROLLBACK', operation: 'the application rolls back after the error', events: [`${ev('rollback')} {"tx":"${s.name}"}`], reaction: [], outcome: 'answered' });
          const res = send([{ event: 'rollback', payload: { tx: s.name } }]);
          reactions[reactions.length - 1].reaction.push(...res.emitted.filter((e) => e.payload.tx === s.name).map(answerText));
        }
        s.i = requests[i].statements.length;
      }
    }
    if (st.every((_, i) => finished(i) && !st[i].waiting)) break;
    const ready = st.map((s, i) => i).filter((i) => !finished(i) && !st[i].waiting);
    if (!ready.length) {
      const blocked = st.map((s, i) => i).filter((i) => st[i].waiting);
      if (!blocked.length) break;
      // Everyone left waits: the waiter's own timer fires (deadlock_timeout; the busy timeout).
      const wi = blocked[0], w = st[wi];
      const res = send([pg ? { event: 'deadlock-check', payload: { tx: w.name } } : { event: 'busy-timeout', payload: { conn: w.name } }]);
      const before = res.emitted.length;
      attribute(res, -1, null, pg ? 'when deadlock_timeout fires' : 'when its busy timeout fires');
      if (!before) { /** @type {Reaction} */ (w.waiting).reaction.push(pg ? 'deadlock_timeout fires and the model answers nothing: the run stops here' : 'its busy timeout fires and the model answers nothing: the run stops here'); break; }
      continue;
    }
    let pick = ready[0];
    if (schedule.length) {
      while (turn < schedule.length && !ready.includes(schedule[turn] - 1)) turn++;
      if (turn < schedule.length) pick = schedule[turn++] - 1;
    } else if (requests.length > 1) {
      pick = ready.includes(turn % requests.length) ? turn % requests.length : ready[0];
      turn = pick + 1;
    }
    advance(pick);
  }
  return {
    library: imp,
    machines: behaviors,
    rows: pg ? [...keys.entries()].map(([row, key]) => ({ key, row })) : [],
    reactions,
  };
}
