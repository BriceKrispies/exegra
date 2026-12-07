# The SQL of store operations (design and as built)

A simulated request (docs/request-simulation.md) reads rows by needs and query terms and writes a change set.
This document is how those store operations become the exact SQL a backend receives, what the database model of
the imported library (docs/model-libraries.md) does with each statement, and how SQL captured from a real run is
held against what the specification predicts. Everything here is generic: it names records, contracts and store
operations, never a project. The example is `tests/fixtures/store-sql/depot` (records `item`, `stock`,
`reservation`, `item-tally`; contracts `reserve`, `cancel`, `stock-report`).

## 1. Store operations and the statements they state

A request runs on the Lean request step. Its result already holds every store operation: the rows each round
loaded, and the writes of the change set the generic commit applied. `src/core/request-sql.js` turns that result,
with the contract's derivation, into statements, in the order a backend receives them:

| Phase | Statement | From |
|---|---|---|
| begin | `BEGIN ...` | the contract writes (a command) or declares `derivation.transaction` |
| load | one `SELECT` per query term under `loads` (round 1), with `FOR UPDATE`/`FOR SHARE` when the term says `lock` | the term, its inputs bound |
| load | one `SELECT` per need, in the round it is first named (round 2 and later re-read only the new needs) | the need's record, field and value |
| commit | `INSERT`, `UPDATE`, `DELETE`, upsert, in change-set order | the writes the commit applied |
| end | `COMMIT`, or `ROLLBACK` when the step refused or the retry budget ran out | the outcome |

A conflict retry repeats begin, loads, writes and end as attempt 2, 3 ...; a read-only contract with no declared
transaction sends its reads alone (autocommit). The rows each statement reads or writes are listed with it
(`record[tenant, key]`); they are what the database model is told (section 5).

New in the specification language for this:

- **`lock`** on a query term: `"update"` or `"share"` (`FOR UPDATE` / `FOR SHARE`); refused with `groupBy` or
  aggregates, as PostgreSQL refuses it. The core evaluates a locking term as the plain term: a lock changes who
  waits, not what is read.
- **`derivation.transaction`**: `{ "isolation": "read-committed" | "repeatable-read" | "serializable" }`, optional.
  Absent on a command means the backend's default level.
- **Upsert** in the change set: a fourth `write` variant `Upsert {record, row, set}`. In the core
  (`formal/Exegra/Req/Store.lean`, `applyWrite`): no row with the key inserts `row`; one row updates it with
  `set` (and its version); more than one is a conflict. `set` empty is "insert if absent".

## 2. Lowering to a dialect

`src/core/store-sql.js` is pure and has no dependency. Two dialects, `sqlite` and `postgres`.

**Tables.** One table per record, named by the record id with `-` as `_` (quoted when it is reserved or not a
plain name). A per-tenant record gets a leading column `tenant` and its primary key is `(tenant, key...)`; a
reference to a per-tenant record is a composite foreign key `(tenant, field)`. Foreign keys are
`DEFERRABLE INITIALLY DEFERRED` (a change set may write a row before the row it refers to, as the commit allows).
Text columns are `COLLATE "C"` on PostgreSQL so its order is the core's (byte order); SQLite's default `BINARY` is
already that. A record with a `version` field keeps it as a column. `createTables` writes the DDL; it is used by the
differential and the capture run, not proposed as a migration.

**Queries.** Each construct of a query term is one clause:

| Term | SQLite | PostgreSQL |
|---|---|---|
| `from`, `as` | `FROM stock AS s` | same |
| `join along` | `JOIN item ON item.sku = s.sku AND item.tenant = ?` | same with `$n` |
| `where` | `WHERE (...)`; a `not` over a comparison of an optional column becomes `NOT ((cmp) IS TRUE)`, since the core's absent comparison is false and SQL's is unknown | same |
| comparison of an enum | its ordinal: `CASE g WHEN 'low' THEN 0 ... END` | same |
| `orderBy` | `ORDER BY s.available DESC, s.sku`; an enum orders by ordinal | adds `NULLS FIRST` (ascending) / `NULLS LAST` (descending) on optional columns: the core puts absent first, as SQLite does |
| `limit` | `LIMIT 10` | same |
| `groupBy`, aggregates | `GROUP BY`; `sum` is `COALESCE(SUM(x), 0)` (the core's sum of nothing is 0) | same |
| aggregates after `limit` | a derived table: `SELECT COUNT(*) ... FROM (SELECT ... LIMIT n) AS q` (the core limits, then groups) | same |
| `lock` | not sent (SQLite has no row locks: the write lock of `BEGIN IMMEDIATE` covers it) | `FOR UPDATE` / `FOR SHARE` |

Visibility is explicit in every statement, as the core's `visible` applies it: a tenant-scoped request adds
`alias.tenant = ?` for each per-tenant source; a row policy for `select` adds its predicate (permissive policies
or'ed, restrictive ones and'ed, as in Lean's `rowAccess`). A load selects every column of every source in source
order (the step loads whole rows); a term with output selects its output columns under their names.

**Writes.**

| Write | SQL |
|---|---|
| insert | `INSERT INTO stock (tenant, sku, available, version) VALUES (?, ?, ?, 1)` (fields in record order; a versioned row starts at 1) |
| update | `UPDATE stock SET available = ?, version = version + 1 WHERE tenant = ? AND sku = ? [AND version = ?]` (the version guard when the write carries one) |
| delete | `DELETE FROM reservation WHERE tenant = ? AND id = ?` |
| upsert | `INSERT ... ON CONFLICT (tenant, key) DO UPDATE SET ... [, version = t.version + 1]`, or `DO NOTHING` when `set` is empty |

**Parameters.** Every value that comes from the request (inputs, the tenant, the principal of a row policy,
written values, keys, versions) is a bound parameter; only literals written in the term itself are inline (as SQL
literals, quotes doubled). PostgreSQL numbers them `$1, $2 ...` in order of appearance; SQLite uses `?`, one per
occurrence. A parameter carries its kind; a driver binds text as text, integers as integers (SQLite: a 64-bit
integer, so it is not stored as a real), booleans as `1`/`0` (SQLite) or `true`/`false` (PostgreSQL, sent as
text in the extended protocol, the server casting it). `paramsText` shows them as the simulate tree does
(`$1 = 't-a', $2 = 2`), and `expandedSql` writes them in as `sqlite3_expanded_sql` does.

**Transactions.**

| Declared | PostgreSQL | SQLite |
|---|---|---|
| nothing, read-only contract | no `BEGIN` (autocommit) | same |
| nothing, a command | `BEGIN` (the server default, read committed) | `BEGIN IMMEDIATE` |
| `read-committed` / `repeatable-read` / `serializable` | `BEGIN ISOLATION LEVEL ...` | `BEGIN IMMEDIATE` if the contract writes or locks, else `BEGIN` (deferred); SQLite is serializable whatever is declared |

## 3. `exegra simulate --backend`

`--backend sqlite|postgres` on a request adds, to the tree and to the JSON result (`result.sql`), every statement
with its exact SQL, its parameters and, when the specification imports the library of that backend, the database
model's reaction. `--concurrent JSON` (a second request: `{contract, input, as, tenant}`) runs two requests
against the model, interleaved statement by statement, or as `--interleave 1,2,2,1,...` says.

```
$ exegra simulate --specs tests/fixtures/store-sql --project depot --contract reserve --state opening \
    --as ann --tenant t-a --input '{"id":"r-3","sku":"s-1","holder":"ann","quantity":2}' --backend postgres \
    --concurrent '{"contract":"reserve","as":"ben","tenant":"t-a","input":{"id":"r-4","sku":"s-1","holder":"ben","quantity":1}}'
`- sql on postgres: 14 statements; model postgres (import use-postgres) reacts
     model rows: a = stock[t-a, s-1], b = item-tally[t-a, s-1]
     1.1 begin the transaction (repeatable-read)
         BEGIN ISOLATION LEVEL REPEATABLE READ
         db: transaction t1 begins at repeatable read; its snapshot is taken at its first statement, not here
     2.1 begin the transaction (repeatable-read)
         ...
     1.2 query from stock s join item on s.sku where s.sku = input sku for update
         SELECT s.sku, s.available, s.version, item.sku, ... FROM stock AS s JOIN item ON item.sku = s.sku
           AND item.tenant = $1 WHERE s.sku = $2 AND s.tenant = $3 FOR UPDATE
         params $1 = 't-a', $2 = 's-1', $3 = 't-a'
         db: reads stock[t-a, s-1] (model row a): the world state's version
         db: request 1 takes its snapshot here
     2.2 query from stock s join item on s.sku where s.sku = input sku for update
         ...
         db: waits for a row lock another transaction holds
         db: then, at request 1's COMMIT: fails with SQLSTATE 40001 (could not serialize access)
     ...
     2.- the application rolls back after the error
         ROLLBACK
         db: rolled back
```

On SQLite the same pair shows request 2's `BEGIN IMMEDIATE` waiting for the write lock and getting it "after
request 1's COMMIT, when its busy handler retries", then running to its own commit.

## 4. Statements as model events

`src/core/db-model.js` sends the statements as events of the imported library's machines and runs them on the
engine like any of the importer's own machines (it reuses a scenario of the library instance and replaces its
steps). Nothing about the database is decided in the mapping; it translates statements into events and the
machines' answers back into words.

| Statement | PostgreSQL (`postgres__mvcc`, transactions t1/t2) | SQLite (`sqlite__writer-lock`, `sqlite__wal`) |
|---|---|---|
| `BEGIN [ISOLATION LEVEL x]` | `begin {tx, level rc/rr/ser}` | `BEGIN IMMEDIATE`: `begin-write {conn}` (answer `write-granted`, or none: a wait); `BEGIN`: nothing until the first read |
| `SELECT` | `read {tx, key}` per modeled row it reads; `lock-read` with `FOR UPDATE`/`FOR SHARE` | outside a write transaction: `read-begin`, then `read`; inside one: nothing (the library models the lock, not the statement) |
| `INSERT` / `UPDATE` / `DELETE` / upsert | `write {tx, key, value}` per modeled row | nothing inside the write transaction |
| `COMMIT` | `commit {tx}` | `commit {conn}`; then a `busy-retry` for each waiter (its busy handler) |
| `ROLLBACK` | `rollback {tx}` | `read-end` for a read transaction |
| autocommit | an implicit read-committed transaction around the statements | a read transaction around them |
| nobody can move | `deadlock-check` (deadlock_timeout firing) | `busy-timeout` for the waiter |

Answers become reactions: `read-result` (with the version read: the world state's or a request's write),
`write-ok`, `committed`, `rolled-back`, `serialization-failure` (40001), `deadlock` (40P01), `in-failed-tx`
(25P02), `write-granted`, `busy` (`SQLITE_BUSY`). An event with no answer is a wait, and the answer that later
comes for it is shown at the statement that waited, with what released it. A failure ends the request: an
application `ROLLBACK` row is added and its later statements are shown as not sent.

**What the model can carry.** The PostgreSQL machine has two transactions and two rows; the mapping chooses as
rows `a` and `b` the rows both requests touch, then rows written, then rows in order of appearance, and says
which rows it does not model. An insert or upsert is modeled as a write of the row: the model has no unique index,
so two inserts of one key wait alike but end differently on the engine (23505), and the reaction says so. The
SQLite machines carry one write lock with waiters and one read transaction over a commit counter.

## 5. Keeping the SQL honest

Three checks, each against something real.

**Goldens** (`tools/store-sql-goldens.js`, `tests/fixtures/store-sql/goldens.json`): every construct of
`tests/fixtures/store-sql/cases.json` (22 query terms, a need, 8 writes, 6 transaction controls) and every
statement of 5 requests, for both dialects. `--write` rewrites them; a change shows as a reviewable diff.

**Differential** (`tools/store-sql-differential.js [--engine sqlite|postgres|all]`): on a scratch database of each
engine (a temporary file for node:sqlite; a PostgreSQL database created with the C collation and dropped after),
the tables are created and seeded with the world state, then

- each query term is lowered and run, and its rows are compared with the Lean evaluation (`req.query`): as a
  multiset, and in order when the term's order is total;
- each request's statements run on a fresh copy, the rows its reads return (cut per source) are compared with the
  rows the step loaded, and the tables after its last statement with the store the step left.

Measured: 32 of 32 agree on node:sqlite (SQLite 3.51) and 32 of 32 on PostgreSQL 17. Taking out the `IS TRUE`,
`NULLS FIRST/LAST` and `COALESCE` adjustments makes 8 of 64 fail (both engines for the nullable `not` and the
empty sum, PostgreSQL alone for the null order), so the check sees those differences.

**Capture check** (`src/core/sql-capture.js`, `tools/sql-capture.js check`): reads what a real run captured and
compares it with the statements `exegra simulate --backend` predicted for the same requests (their JSON results,
in the order the requests ran):

- *SQLite trace*: one statement per entry ending in `;`, as a trace callback (`sqlite3_trace_v2`,
  `SQLITE_TRACE_STMT`) or the shell's `.trace` writes it, prepared (`?`, values unseen: the match is by text and the
  report counts it so) or expanded (`sqlite3_expanded_sql`, values written in);
- *PostgreSQL log* with `log_statement = 'all'` and any `log_line_prefix`: `LOG:  statement: ...` (simple protocol)
  or `LOG:  execute <name>: ...` with `DETAIL:  Parameters: $1 = '...'` (extended), tab continuation lines; the
  session is taken from a `[pid]` in the prefix.

The two sequences are aligned in order (longest common subsequence). The report lists every captured statement
the specification does not predict, and every predicted statement that was not seen; a captured statement that is
a predicted one with other values is named as such. `--ignore REGEX` sets aside session setup a system sends that
no store operation states (listed apart). Exit status 1 when either list is non-empty.

`tools/sql-capture.js run` produces a capture on the real engines: it creates and seeds a scratch database from the
project and world state, runs the predicted statements with their parameters bound as a driver binds them, and
writes what the engine reports: on SQLite each statement's `expandedSQL` (node:sqlite has no trace hook; this is
the text a trace callback gets from `sqlite3_expanded_sql`), on PostgreSQL the server's own `log_statement`
messages, received on the session (`SET client_min_messages = 'log'`, `SET log_statement = 'all'`, for that session
only) and written in the server log's form with `log_line_prefix = '%m [%p] '`.

End to end on the depot example, `reserve` then `cancel`, both captures match all 13 predicted statements; so does
a trace written by the sqlite3 shell's own `.trace` running the same SQL (`sqlite-shell.trace`). The negative
fixtures are refused: a SQLite trace with a changed value, an extra `SELECT` and a missing `DELETE`; a PostgreSQL
log with a `SET search_path`, a changed parameter and a missing need. The fixtures are in
`tests/fixtures/store-sql/capture` and `tests/core/store-sql.test.js` checks them.

```
node tools/sql-capture.js check --predicted reserve.json --predicted cancel.json --capture postgres-bad.log
postgres: 13 captured, 13 predicted, 11 matched
unpredicted (capture line 2, session 322617): SET search_path TO public
unpredicted (capture line 9, session 322617): INSERT INTO reservation (...) VALUES ($1, $2, $3, $4, $5)  ['t-a', 'r-3', 's-1', 'ann', '20']
  the same statement with other values as predicted statement 1.5
not seen (request 1, statement 5: insert reservation {...}): INSERT INTO reservation ...  ["t-a", "r-3", "s-1", "ann", 2]
not seen (request 2, statement 2: need reservation.id = "r-1"): SELECT reservation.id, ... FROM reservation WHERE ...
the capture and the specification differ
```

## 6. Open questions for the owner (follow-up: WG-6447)

1. **Physical names.** Tables and columns are the record and field ids (`-` as `_`), and the tenant column is
   `tenant`. A real system has its own names. *Recommendation:* an optional `storage` mapping on a record
   (`table`, per-field `column`, the tenant column) that only the lowering reads; until then the capture check
   reports a renamed table as unpredicted, which is the right failure.
2. **Row-level security or explicit predicates.** The lowering writes tenant scope and row policies into every
   statement. A system that enforces them with PostgreSQL RLS sends statements without them. *Recommendation:*
   keep explicit predicates as the default (they are what the core proves, statement by statement) and add a
   per-backend option `visibility: "rls"` that leaves them out and emits the `CREATE POLICY` text instead, with the
   differential running under a non-owner role.
3. **SQLite begin mode.** `BEGIN IMMEDIATE` for anything that writes or locks, deferred otherwise. Some systems
   always use `IMMEDIATE`, some `DEFERRED` with upgrade. *Recommendation:* leave the rule as it is (it avoids
   `SQLITE_BUSY` on upgrade, which the library models) and let `derivation.transaction` gain `sqliteBegin` only
   when a system needs another.
4. **Upsert in the change set.** Added as a fourth write. An alternative is to keep three and let a backend
   recognise "read, then insert or update". *Recommendation:* keep the explicit upsert; the read-then-write form
   is a different statement sequence with a different race, and the specification should say which one it means.
5. **Session setup.** Drivers and pools send statements no store operation states (`SET`, `SHOW`, `SELECT 1`,
   `DISCARD ALL`, `PRAGMA`). *Recommendation:* the specification declares them per backend as a list the capture
   check expects to see anywhere (instead of a free `--ignore`), so an unknown `SET` still fails.
6. **Ties and limits.** The core orders stably by store order; SQL does not promise an order among ties, so a
   `limit` over a non-total order can pick other rows. *Recommendation:* refuse (as a warning first) a term with
   `limit` whose order is not total over its key, and say in the differential which comparisons were multisets.
7. **Re-reads per round.** A need first named in round 2 is read in round 2 only; earlier needs are not read
   again. A system may re-read. *Recommendation:* keep this (it is what the step loads) and let a declared
   re-read be a property of the contract if a system shows one in a capture.
8. **The model's size.** The PostgreSQL machine holds two rows and two transactions, so reactions are about the
   two rows chosen; inserts are modeled as updates. *Recommendation:* when a contract's conflicts involve a third
   row or unique-index races, grow the library (a third key, an insert event with 23505), recorded against the
   engine as the other scenarios are, rather than widening the mapping.

## 7. What is not covered

- Outer joins, `offset`, `having`, `distinct`, subqueries, `in` lists, set operations: the query terms do not have
  them (docs/request-simulation.md 14.1).
- `FOR UPDATE NOWAIT` / `SKIP LOCKED`, savepoints, advisory locks, `LOCK TABLE`, `SET TRANSACTION` after `BEGIN`.
- Statements a hand-written stand-in sends: a stand-in's effect is data, not SQL.
- Prepared-statement names: the capture check ignores the name in `execute <name>:`.
- More than two concurrent requests; a SQLite rollback of a write transaction (the library has no event for it).
- Schema migration: `createTables` is for scratch databases; it is not a migration plan.
- The differential runs on the depot example and its cases, not on every specification: a construct is covered
  when a case uses it.
