# Model libraries

A model library is a specification of a part of the world that many systems use, kept once in the Exegra repository and imported by the specifications that run on it (WG-6420). Its machines join the importer's model and run beside the importer's own in one engine input, so a claim of a system can be checked against the behaviour of the database it stores into, its faults included. Two libraries ship: `libraries/sqlite` and `libraries/postgres`.

The code is `src/core/libraries.js` (reading, validating and splicing), the `imports` section and `import` entity of `src/core/metamodel.json`, `readLibraryFile` in `tools/workspace.js` (where the CLI finds libraries) and `tools/library-fidelity.js` with `tools/pg-wire.js` (the fidelity harness on the real engines).

## A library file

A library is `libraries/<id>/library.jsonc`: a `library` header and sections of entities.

```jsonc
{
  "library": {
    "id": "counter", "name": "Counter", "version": "1.2.0",
    "description": "...",
    "models": ["what the library models, one sentence each"],
    "doesNotModel": ["what it leaves out, one sentence each"]
  },
  "components": [ { "id": "counter__counter", "name": "Counter", "category": "storage", "purpose": "Holds a count." } ],
  "events": [ { "id": "counter__increment", "name": "Increment" }, ... ],
  "behaviors": [ { "id": "counter__store", "subject": "counter__counter", ... } ],
  "faults": [ ... ], "scenarios": [ ... ], "claims": [ ... ]
}
```

- **Sections**: `components`, `relationships`, `events`, `behaviors`, `faults`, `failureModes`, `faultModels`, `scenarios`, `assumptions` and `claims`. Anything else is `library.section-invalid`.
- **No imports** (decided): a library may not import another library (`library.import-forbidden`). A specification that needs two libraries imports both and binds them in its own text.
- **Namespace**: every id the library declares, the states and transitions inside its behaviours included, begins with `<id>__` (`sqlite__writer-lock`, `postgres__mvcc`); otherwise `library.namespace-missing`. Two libraries therefore never collide, and an importer sees at a glance which entities are a library's.
- **Self-contained**: a library refers only to its own entities, by a reference or by an expression (a guard, an effect, a claim expression that reads another machine): `library.reference-outside` otherwise. Only the importer's bindings point out of it.
- **Version**: `version` is `MAJOR.MINOR.PATCH`. See [Versions](#versions) for the bump policy.
- **Its own claims**: a library carries claims about its machines with their negatives, verified when the importer is checked (`exegra claims`, `exegra prove`), so an importer inherits a model whose properties are established, and sees them break when it injects the library's faults.
- **Its claims stay the library's**: a claim a library declares is the library's evidence, verified in the library's own check specification under the assumptions that specification makes. An importer that declares fault models does not receive `gap.no-fault-model` for it, however many instances it imports; the claim stays in the importer's model, listed by `claims` and evaluable there. The importer's own claims are unchanged: one of kind invariant, temporal or measured that names no fault model is still `gap.no-fault-model` (WG-6456).

`libraries/<id>/spec.jsonc` beside it is the library's check specification: a small specification that imports the library (and, for the shipped ones, holds the `replays` claims of the fidelity traces, whose negatives name the library's wrong variants). `node cli/exegra.js validate|claims|prove --specs libraries --project <id>` checks a library through it.

## Importing a library

A specification imports a library with an entity of its `imports` section:

```jsonc
"imports": [
  { "id": "use-counter", "library": "counter", "versions": { "min": "1.0.0", "below": "2.0.0" },
    "bind": [
      { "element": "counter__counter", "to": "app-store" },
      { "event": "counter__increment", "to": "app-bump" }
    ] }
]
```

Exegra splices the library's entities into the importing text at the end of their sections (the importing text is kept byte for byte) and analyses the combined text: validation, claims, simulation and proof read one model. Every location in a library entity names its file (`loc.file`, `file` in the CLI's diagnostics), and `validate` lists the imported libraries with their versions. A scenario of the importer lists library behaviours beside its own:

```jsonc
"scenarios": [ { "id": "app-run", "behaviors": ["app-client", "counter__store"], "steps": [ { "at": 0, "event": "app-start" } ] } ]
```

and its machines run as one system. **Composition is the kernel's** ([composition.md](composition.md#the-one-rule-composition-is-the-kernels)): listing machines in one engine input; there is no second engine and nothing of the library is interpreted in JavaScript. A claim of the importer may name library variables (`counter__store.value`) and inject the library's faults in its negatives.

### Instances

An import may give the library an alias with `as`. Every id of that instance is then in the alias's namespace instead of the library's: `sqlite__` becomes `primary__`, and the library's names are rewritten wherever they occur, in ids, references and expressions (`sqlite__wal.committed` becomes `primary__wal.committed`). One model may therefore hold several instances of one library, each with its own bindings:

```jsonc
"imports": [
  { "id": "use-primary", "library": "sqlite", "as": "primary", "bind": [ { "element": "sqlite__database", "to": "primary-host" } ] },
  { "id": "use-replica", "library": "sqlite", "as": "replica", "bind": [ { "element": "sqlite__database", "to": "replica-host" } ] }
]
```

Bindings name the library's entities by their names in the library file (`sqlite__database`), and apply to their instance only. A scenario lists the instances' machines (`primary__wal`, `replica__wal`) beside the importer's, and a claim may read both and inject either instance's faults. The library's own claims are instanced with it. An alias is a lowercase name of letters, digits and single hyphens (`import.alias-invalid` otherwise); two imports with one namespace, whether one library twice without aliases, one alias twice, or an alias equal to another import's library id, are `import.collision`. `validate` lists each instance with its namespace and alias. `tests/fixtures/libraries/instances.jsonc` is the example.

### Bindings

A binding brings a library entity into the importer's scope, so that the importer's own structure, not the library's, decides where the library sits and what drives it.

- **Element**: `{ "element": "<top-level library component>", "to": "<importer component>" }` places the library component under the importer's component (it becomes its `parent`). A store contract of a system can then be realised by either library: bind `sqlite__database` or `postgres__cluster` under the same component.
- **Event**: `{ "event": "<library event>", "to": "<importer event>" }` replaces the library's event by the importer's: the library's declaration is dropped and every place the library names it names the importer's event instead. The library's machines then consume (or emit) the importer's event directly; no adapter machine is needed.

Bindings are applied to the library text before splicing and add no line, so a location in a library keeps its line (its column may move on a rewritten line).

### What is refused

| Code | Refused |
|---|---|
| `import.unknown` | No library file declares the imported library. |
| `import.collision` | Two imports with one namespace (one library twice without distinct aliases, one alias twice), or an id that both the importer and a library declare (the message names both places). |
| `import.alias-invalid` | An alias that is not a lowercase name of letters, digits and single hyphens. |
| `import.version-mismatch` | The library's version is outside the import's range, or the library states none while a range is given. |
| `import.versions-invalid` | A malformed range (`min` not below `below`, not `MAJOR.MINOR.PATCH`). |
| `import.bind-unknown` | A binding names an element or event the library does not declare. |
| `import.bind-invalid` | A binding whose target is not the importer's own component (element) or event (event), or a bound element that is not a top-level component of the library. |
| `library.syntax`, `library.header-missing`, `library.header-invalid`, `library.section-invalid` | The library file is not JSONC, has no or a malformed header, or declares a section a library may not. |
| `library.import-forbidden` | A library that imports another library. |
| `library.namespace-missing` | A library id outside `<id>__`. |
| `library.reference-outside` | A library entity that refers to an entity the library does not declare, or a library expression that reads a machine the library does not declare. |
| `library.breaking-change` | A library version that removes or renames an entity, or changes an event's payload, that a released version of the same major version declared. |
| `import.library-entity` | A transaction (`exegra apply`, the app) that edits a library entity: transactions edit only the importing specification; a library is changed in its own file. |

Each rule has a refused fixture in `tests/fixtures/libraries/refused/<code>.jsonc` (or `<code>~<variant>.jsonc`), checked by `tests/core/libraries.test.js`, except the library-file checks `library.syntax`, `library.header-invalid` and `library.section-invalid`.

### Where libraries are found

Decided (WG-6420): libraries are read only from the `libraries/` directory of the Exegra repository. The CLI reads `libraries/<id>/library.jsonc` (`readLibraryFile`, `tools/workspace.js`) whichever specs directory the project is in, and the app receives the imported library files with the project. There is no search path and no import from another repository: a library that many systems share is added here.

### Versions

Decided (WG-6420): renaming or removing an entity, or changing an event's payload, needs a new major version. Adding entities, changing a behaviour's internals or adding a claim is a minor or patch version. An importer's range normally stops below the next major (`"versions": {"min": "1.0.0", "below": "2.0.0"}`), so a breaking change never reaches it unannounced.

The policy is enforced. `libraries/<id>/released.json` records what each released version declared: the ids of its top-level entities and the payload of each event (field names and types, in order). `node tools/library-versions.js --record <id>` adds the current version to it (a version already recorded with other content is refused: a released version is fixed). When a library is read, every recorded version of the same major version, up to the current one, is compared with the file: an entity it declared that is gone, or an event payload that changed, is `library.breaking-change`, naming them and the major version to move to. The check covers top-level entities only: renaming a state or transition inside a behaviour is not detected, though an importer's claim that names one would break (follow-up in WG-6420's report).

## The SQLite library

`libraries/sqlite/library.jsonc`, version 2.0.0, models SQLite in WAL mode at the level of transactions (its header lists what it models and what it does not). Its machines:

| Machine | What it models |
|---|---|
| `sqlite__writer-lock`, `sqlite__client-a`, `sqlite__client-b`, `sqlite__client-c` | One writer at a time (`BEGIN IMMEDIATE`). Up to three writers wait; a commit releases the lock without handing it over, and the first retry of a waiter's busy handler (`sqlite__busy-retry`, an environment timer) or new `BEGIN IMMEDIATE` that finds it free gets it, in no fixed order; a waiter whose busy timeout fires first gets `SQLITE_BUSY`. A write in a read transaction (an upgrade) gets `SQLITE_BUSY` at once while another connection holds the lock, without calling the busy handler, and the lock when it is free and the snapshot is current. |
| `sqlite__wal`, `sqlite__reader`, `sqlite__upgrader` | WAL snapshots: a read transaction sees the commits before its first read and none after; a write in a stale read transaction with the lock free fails at once with `SQLITE_BUSY_SNAPSHOT`; a PASSIVE checkpoint copies only up to the oldest open snapshot and reports itself incomplete otherwise; a process crash keeps every commit. |
| `sqlite__pipeline` | The fsync points of a commit (WAL write, WAL fsync, acknowledgement) and of a checkpoint (copy, database fsync, WAL reset); power loss at any of them, `synchronous=FULL` versus `NORMAL`, and a process crash, which keeps the page cache. Each acknowledgement (`sqlite__p-acked`) and the recovery after a crash (`sqlite__p-recovered`) are events an importer can observe. |
| `sqlite__hosts` | One host at a time. In WAL mode every process using the database must be on the same host: the WAL index is shared memory and WAL does not work over a network filesystem ([wal.html](https://www.sqlite.org/wal.html), section 1). A volume can be attached to two hosts (a multi-attach block device) and SQLite's own lock does not stop the second, so a host opens the database only while the volume is attached to it and no other host's process writes it (fenced, or the volume detached from it). The model states the premise; it does not model two hosts sharing a WAL database, which SQLite does not support. |
| `sqlite__backup` | A Litestream-style replica shipping the primary's committed state on its own schedule: shipments, commits and the loss of the primary are simultaneous at some ticks, so exploration tries every order; a restore after losing the primary has the last shipped prefix. |

Claims (each verified by exploration with `exegra claims`, each with at least one negative that breaks it through the defect it names): `sqlite__single-writer`, `sqlite__busy-timeout-honoured`, `sqlite__waiter-gets-lock` (negative: the lock not released), `sqlite__waiters-all-commit`, `sqlite__upgrade-busy-at-once`, `sqlite__upgrade-never-over-holder`, `sqlite__upgrade-when-free`, `sqlite__stale-upgrade-refused`, `sqlite__read-snapshot-stable`, `sqlite__checkpoint-respects-readers`, `sqlite__process-crash-keeps-wal`, `sqlite__acked-survives-power-loss` (negatives: `synchronous=NORMAL`; a WAL reset before the database fsync), `sqlite__acked-survives-process-crash`, `sqlite__one-host-writes`, `sqlite__replica-lag-bounded`, `sqlite__backup-loss-window`, `sqlite__restore-is-shipped-prefix`. The bounds of the last three are tight: one less is refuted by exploration.

It does not model SQL, pages and frames, real durations (a busy timeout and a retry are events), more than one open read transaction, shared-cache or rollback-journal mode, torn pages and media failure, or two hosts using one WAL database.

## The PostgreSQL library

`libraries/postgres/library.jsonc`, version 2.0.0:

| Machine | What it models |
|---|---|
| `postgres__mvcc`, `postgres__observer`, `postgres__outcomes` | Two keys and two transactions. Read committed takes a snapshot per statement; repeatable read and serializable take one at the transaction's first statement that is not transaction control, a write included (not at `BEGIN`). Row locks: `UPDATE` and `SELECT ... FOR UPDATE` wait for a row the other transaction locked; when it ends, read committed goes on with the newest row, repeatable read fails with 40001 if the holder committed a change of it; a repeatable-read update of a row changed and committed after its snapshot fails with 40001 at once. Deadlock: the transaction whose `deadlock_timeout` fires while the other waits for it fails with 40P01. An error aborts the transaction and releases its locks at once (before the client's `ROLLBACK`). Serializable snapshot isolation for two transactions: the second to commit of two **overlapping** transactions that each read what the other wrote fails with 40001; transactions that did not overlap both commit; read committed commits both (write skew). |
| `postgres__database` | `max_connections` of the server and a configurable `CONNECTION LIMIT` of a database (53300, with the scope), the slot of a closed session freed only when its backend exits, `CREATE DATABASE` refused in a transaction block (25001) and for an existing name (42P04), `DROP DATABASE` refused while in use or from the database itself (55006) unless `WITH (FORCE)`, a connection to a missing database (3D000). |
| `postgres__ddl-lock` | One table's lock queue: `ALTER TABLE` (ACCESS EXCLUSIVE) waits behind ACCESS SHARE holders, later readers queue behind the waiting DDL and stay blocked for as long as the DDL holds its lock; `lock_timeout` ends a waiting session's wait with 55P03, and when it ends the DDL's wait the queue goes through. |
| `postgres__replication` | `synchronous_commit` off, local, remote_write, on and remote_apply with a synchronous standby s1 and an asynchronous s2: when each level returns `COMMIT`, what promoting either standby keeps, a standby operating-system crash losing WAL written but not flushed, a cancelled wait returning a commit that is only local (with a WARNING), and a primary restart marking the commits that waited for the standby committed and visible. |
| `postgres__recovery` | Continuous archiving and point-in-time recovery: a base backup, WAL archived by `archive_command` on its own schedule, recovery to the latest position or to a target, refused before the base backup or beyond the archive. |

Claims (verified by exploration, each with a negative): `postgres__repeatable-read-stable`, `postgres__read-committed-sees-commit`, `postgres__snapshot-at-first-statement`, `postgres__snapshot-not-at-begin`, `postgres__serializable-prevents-write-skew`, `postgres__serializable-commits-without-overlap`, `postgres__read-committed-write-skew`, `postgres__for-update-serializes`, `postgres__repeatable-read-no-lost-update`, `postgres__deadlock-resolved`, `postgres__connection-limit`, `postgres__max-connections`, `postgres__create-db-once`, `postgres__drop-only-unused`, `postgres__locks-compatible`, `postgres__lock-timeout-frees-queue`, `postgres__ddl-blocks-reads`, `postgres__sync-failover-keeps-acked` (seven negatives: off, local, remote_write with a standby crash, no synchronous standby named, a cancelled wait, a primary restart, promoting the asynchronous standby), `postgres__restart-keeps-acked`, `postgres__remote-apply-visible-on-standby`, `postgres__pitr-loss-window` (tight), `postgres__pitr-stops-at-target`, `postgres__pitr-never-beyond-archive`. The acknowledged-commit claim holds only under its stated conditions (level on, a synchronous standby named, no cancelled wait, no restart, the synchronous standby promoted); each condition dropped is one of its negatives.

It does not model SQL beyond two keys, predicate locks on ranges, SSI with more than two transactions or a 40001 raised before `COMMIT`, lock modes other than ACCESS SHARE, ACCESS EXCLUSIVE and FOR UPDATE, real replication positions, quorum commit and failover timing, timelines and time-based recovery targets, or `superuser_reserved_connections`.

## Statements as library events

`exegra simulate --backend sqlite|postgres` sends a simulated request's SQL statements to these machines as their
events and shows what they answer beside each statement (a lock wait, a snapshot, 40001, `SQLITE_BUSY`):
docs/store-sql.md, section 4.

## Fidelity: replaying the real engines

A model is only as good as its agreement with the engine. `tools/library-fidelity.js` runs scenarios on the real engines, records each run as a trace and replays it through the library's machines ([simulation.md](simulation.md#replaying-a-trace-recorded-outside-exegra)):

```sh
node tools/library-fidelity.js --record                 # record on node:sqlite and PostgreSQL, then replay
node tools/library-fidelity.js                          # replay the traces already recorded
node tools/library-fidelity.js --engine postgres --record --pg-url postgres://user:pw@host:port/db
node tools/library-fidelity.js --record --only postgres-deadlock   # record one trace
```

- **SQLite** runs on `node:sqlite` (the SQLite built into Node): connections on the main thread, worker threads for writers that wait, a child process killed for a crash, and the online backup API for shipping.
- **PostgreSQL** runs on the server `--pg-url` names (default the local container of the Strata repository, `EXEGRA_FIDELITY_PG_URL` overrides it) through `tools/pg-wire.js`, a minimal client of the wire protocol (no dependency). The harness creates a scratch database and drops it afterwards, and a scratch role for the connection limit (a database's limit does not bind a superuser).
- **Row order is observed order.** Every row is stamped with the time it was observed, on a clock the worker threads share, and the rows are written in the order of those times: the answer to a statement that waited, or a worker's grant, takes its place by when it arrived. A timer the engine does not show otherwise (the busy timeout, a busy-handler retry that got the lock, `lock_timeout`, `deadlock_timeout`) is recorded as its own event just before the answer it caused.
- **A recording that contradicts its scenario is refused.** Each scenario states what the engine must do: whether a statement waits for a lock (checked in `pg_locks`) or answers at once, whether a SQLite writer waited, and the exact error code (`SQLITE_BUSY` 5 versus `SQLITE_BUSY_SNAPSHOT` 517; SQLSTATE 40001, 40P01, 55P03, 53300 with its scope, 42P04, 55006, 25001, 3D000). When the engine does otherwise the run fails and nothing is written for that trace; a race the scenario needs to go one way (the barging writer in `sqlite-lock-barge`) is refused the same way when it went the other.
- **Traces** are `libraries/<id>/fidelity/<name>.jsonl`, untimed rows `{seq, event, payload}`. `recorded.json` beside them names the engine version, each trace's digest and what the harness observed (the measured waits, which statements blocked, the error codes, the checkpoint counters, the order the waiters got the lock). A recording also writes the trace's new digest into its `replays` claim.
- **Every trace is a `replays` claim of the check specification, and every such claim names wrong variants.** A negative `{"faults": [...]}` of a replays claim names enable-transition faults of the library: wrong beliefs about the engine, as defects of its machines. The claim is verified only when the trace replays and each wrong variant diverges ([claims-and-evidence.md](claims-and-evidence.md#replay-claims)). The harness evaluates the same claims and reports where each variant diverges.

The recorded traces (SQLite 3.51.3, PostgreSQL 17.12), each with the wrong variants its claim names and where they diverge:

| Trace | Machines | What it shows | Wrong variants |
|---|---|---|---|
| `sqlite-lock-busy` | writer lock | A second writer waits its 200 ms busy timeout: `SQLITE_BUSY`. | timeout ignored (unpredicted `SQLITE_BUSY`); no write lock (a grant that never comes) |
| `sqlite-lock-wait` | writer lock | A waiting writer gets the lock on a busy-handler retry after the holder commits. | lock not released (unpredicted grant) |
| `sqlite-lock-barge` | writer lock | Two writers wait; after the commit a new writer gets the free lock first; the waiters then get it in the order their retries find it free (recorded: c before b, though b asked first). | lock handed to the first waiter (the grant goes to d, not b) |
| `sqlite-upgrade-busy` | writer lock, WAL | An upgrade while another connection holds the lock gets `SQLITE_BUSY` after 0 ms (busy timeout 2 s); after the holder commits, the stale transaction's upgrade gets 517. | upgrade waits (unpredicted `SQLITE_BUSY`); upgrade ignores the lock (a grant that never comes) |
| `sqlite-upgrade-ok` | writer lock, WAL | An upgrade with the lock free and a current snapshot commits; a later read sees it. | upgrades refused |
| `sqlite-snapshot-checkpoint` | writer lock, WAL | A read snapshot holds across commits; a checkpoint during it is incomplete, after it complete. | snapshot ignored (read 3, recorded 2); checkpoint ignores readers (complete, recorded incomplete) |
| `sqlite-busy-snapshot` | writer lock, WAL | A write in a stale read transaction fails at once (517) although the busy timeout is 2 s. | stale upgrade allowed |
| `sqlite-process-crash` | writer lock, WAL | A process killed after three commits with `synchronous=OFF` keeps all three. | crash loses the WAL (0 rows, recorded 3) |
| `sqlite-backup-restore` | backup | A restore after losing the primary has the last shipped count, not the last committed. | restore claims the latest (5, recorded 4) |
| `postgres-visibility-rr`, `postgres-visibility-rc` | MVCC | A concurrent commit is invisible to repeatable read, visible to read committed. | snapshot ignored; read committed keeps its snapshot |
| `postgres-snapshot-at-first-read` | MVCC | A repeatable-read transaction sees a commit made after its `BEGIN` but before its first read. | snapshot at `BEGIN` |
| `postgres-snapshot-by-write` | MVCC | A repeatable-read transaction whose first statement is an `UPDATE` does not see a commit made after it. | a write takes no snapshot (5, recorded 1) |
| `postgres-write-skew-ser`, `postgres-write-skew-rc` | MVCC | Serializable fails the second commit with 40001; read committed commits both. | SSI skipped; read committed serializes |
| `postgres-ssi-no-overlap` | MVCC | Two serializable transactions that each read what the other wrote, but did not overlap, both commit. | SSI ignores overlap (a 40001 that never comes) |
| `postgres-row-lock-rc` | MVCC | `FOR UPDATE` waits for the holder and returns its committed value. | `FOR UPDATE` ignores the row lock |
| `postgres-row-lock-rr` | MVCC | A repeatable-read `UPDATE` waits for the holder, then fails with 40001. | `UPDATE` ignores the row lock |
| `postgres-rr-update-conflict` | MVCC | A repeatable-read `UPDATE` of a row changed after its snapshot fails with 40001 at once. | lost update |
| `postgres-deadlock` | MVCC | A deadlock: 40P01 to the first waiter, whose locks are released at once, so the other's update returns before the `ROLLBACK`. | deadlock undetected |
| `postgres-connections-and-drop` | database | `max_connections`, 25001, 42P04, the limit (53300, scope database), a slot freed when the backend exits, `ALTER DATABASE ... CONNECTION LIMIT`, 55006 twice, `WITH (FORCE)`, 3D000. | over the limit; create of an existing name; drop while in use |
| `postgres-ddl-lock-timeout`, `postgres-ddl-gets-lock` | DDL lock | A reader queued behind a waiting `ALTER TABLE` is served when the DDL times out, or after the DDL commits. | exclusive over shares; readers jump the queue |
| `postgres-ddl-held` | DDL lock | A reader stays blocked while the DDL holds its lock until its own `lock_timeout` fires (55P03). | reads go on during the DDL |

What the traces cannot reach: power loss (a harness cannot cut a disk's power; the fsync claims rest on the model and SQLite's documented guarantees), volumes and hosts, replication and failover (the local container has no standby), continuous archiving and recovery (no archive), the server-wide `max_connections` being reached (the harness records the server's value as an input, but cannot exhaust a shared server), and real durations (the timers are events; `recorded.json` keeps the measured waits as observations only).
