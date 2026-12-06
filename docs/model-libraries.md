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

`libraries/<id>/spec.jsonc` beside it is the library's check specification: a small specification that imports the library (and, for the shipped ones, declares the wrong model variants and the `replays` claims of the fidelity traces). `node cli/exegra.js validate|claims|prove --specs libraries --project <id>` checks a library through it.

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

`libraries/sqlite/library.jsonc`, version 1.0.0, models SQLite in WAL mode at the level of transactions (its header lists what it models and what it does not). Its machines:

| Machine | What it models |
|---|---|
| `sqlite__writer-lock`, `sqlite__client-a`, `sqlite__client-b` | One writer at a time (`BEGIN IMMEDIATE`); a second writer waits, and gets `SQLITE_BUSY` when its busy timeout fires first or the lock when the holder commits first. |
| `sqlite__wal`, `sqlite__reader` | WAL snapshots: a read transaction sees the commits before its first read and none after; a write in a stale read transaction fails at once with `SQLITE_BUSY_SNAPSHOT`; a PASSIVE checkpoint copies only up to the oldest open snapshot and reports itself incomplete otherwise; a process crash keeps every commit. |
| `sqlite__pipeline` | The fsync points of a commit (WAL write, WAL fsync, acknowledgement) and of a checkpoint (copy, database fsync, WAL reset); power loss at any of them, `synchronous=FULL` versus `NORMAL`, and a process crash, which keeps the page cache. |
| `sqlite__hosts` | One volume, two hosts: SQLite's lock is per host, so after the volume moves a second host may open the file while the first still writes, unless the first is fenced. |
| `sqlite__backup` | A Litestream-style replica shipping the primary's committed state periodically; a restore after losing the primary has the last shipped prefix. |

Claims (each verified by exhaustive exploration and proved by `exegra prove`, with at least one negative that breaks it): `sqlite__single-writer`, `sqlite__busy-timeout-honoured`, `sqlite__waiter-gets-lock`, `sqlite__read-snapshot-stable`, `sqlite__checkpoint-respects-readers`, `sqlite__acked-survives-power-loss` (negatives: `synchronous=NORMAL`; a WAL reset before the database fsync), `sqlite__acked-survives-process-crash`, `sqlite__fenced-single-host`, `sqlite__replica-lag-bounded`, `sqlite__restore-is-shipped-prefix`.

It does not model SQL, pages and frames, real durations (a busy timeout is an event), shared-cache or rollback-journal mode, torn pages and media failure, or a lock shared across hosts by a network filesystem.

## The PostgreSQL library

`libraries/postgres/library.jsonc`, version 1.0.0:

| Machine | What it models |
|---|---|
| `postgres__mvcc`, `postgres__observer` | Two keys and two transactions. Read committed takes a snapshot per statement; repeatable read and serializable take one at the transaction's first statement (not at `BEGIN`). Serializable snapshot isolation for two transactions: the second to commit of two that each read what the other wrote fails with 40001; read committed commits both (write skew). |
| `postgres__database` | `CREATE DATABASE` refused in a transaction block (25001), a database's `CONNECTION LIMIT` (53300), `DROP DATABASE` refused while in use (55006) unless `WITH (FORCE)`, a connection to a missing database (3D000). |
| `postgres__ddl-lock` | One table's lock queue: `ALTER TABLE` (ACCESS EXCLUSIVE) waits behind an ACCESS SHARE holder, and a later reader queues behind the waiting DDL; `lock_timeout` ends the DDL's wait with 55P03 and lets the queue through. |
| `postgres__replication` | Synchronous versus asynchronous replication: a commit acknowledged before the standby has it is lost when the standby is promoted. |

Claims (verified and proved, each with a negative): `postgres__repeatable-read-stable`, `postgres__read-committed-sees-commit`, `postgres__serializable-prevents-write-skew`, `postgres__read-committed-write-skew`, `postgres__connection-limit`, `postgres__drop-only-unused`, `postgres__locks-compatible`, `postgres__lock-timeout-frees-queue`, `postgres__sync-failover-keeps-acked`.

It does not model SQL beyond two keys, row-level write conflicts (blocking on a concurrently updated row), predicate locks, SSI with more than two transactions, lock modes other than ACCESS SHARE and ACCESS EXCLUSIVE, deadlocks, real replication positions and timing, or the server-wide `max_connections`.

## Fidelity: replaying the real engines

A model is only as good as its agreement with the engine. `tools/library-fidelity.js` runs scenarios on the real engines, records each run as a trace and replays it through the library's machines ([simulation.md](simulation.md#replaying-a-trace-recorded-outside-exegra)):

```sh
node tools/library-fidelity.js --record                 # record on node:sqlite and PostgreSQL, then replay
node tools/library-fidelity.js                          # replay the traces already recorded
node tools/library-fidelity.js --engine postgres --record --pg-url postgres://user:pw@host:port/db
```

- **SQLite** runs on `node:sqlite` (the SQLite built into Node): two connections, a worker thread for a writer that waits, a child process killed for a crash, and the online backup API for shipping.
- **PostgreSQL** runs on the server `--pg-url` names (default the local container of the Strata repository, `EXEGRA_FIDELITY_PG_URL` overrides it) through `tools/pg-wire.js`, a minimal client of the wire protocol (no dependency). The harness creates a scratch database and drops it afterwards, and a scratch role for the connection limit (a database's limit does not bind a superuser).
- **Traces** are `libraries/<id>/fidelity/<name>.jsonl`, untimed rows `{seq, event, payload}` in the order the harness saw them, written in the library's events: what the client sent and what the engine answered. A timer the engine does not show otherwise (the busy timeout, `lock_timeout`) is recorded as its own event just before the error it caused. `recorded.json` beside them names the engine version, the machines each trace replays through, its digest, and what the harness observed (the measured busy wait, the checkpoint counters, where 40001 was raised).
- **Every trace must replay** without a divergence, and each **wrong model variant** in the check specification (behaviours `<id>-check-wrong-*`) must diverge on the traces listed for it. The check specifications also hold one `replays` claim per trace (with the trace's digest, and a negative that drops its last row), so `exegra claims` re-checks the agreement and a re-recorded trace that changed is noticed.

The recorded traces (SQLite 3.51.3, PostgreSQL 17.12):

| Trace | Machines | What it shows |
|---|---|---|
| `sqlite-lock-busy` | `sqlite__writer-lock` | A second writer's busy timeout expires: `SQLITE_BUSY`. |
| `sqlite-lock-wait` | `sqlite__writer-lock` | A second writer waits and gets the lock when the first commits. |
| `sqlite-snapshot-checkpoint` | `sqlite__wal` | A read snapshot holds across commits; a checkpoint during it is incomplete, after it complete. |
| `sqlite-busy-snapshot` | `sqlite__wal` | A write in a stale read transaction fails at once (517) although the busy timeout is 2 s. |
| `sqlite-process-crash` | `sqlite__wal` | A process killed after three commits with `synchronous=OFF` keeps all three. |
| `sqlite-backup-restore` | `sqlite__backup` | A restore after losing the primary has the last shipped count, not the last committed. |
| `postgres-visibility-rr`, `postgres-visibility-rc` | `postgres__mvcc` | A concurrent commit is invisible to repeatable read, visible to read committed. |
| `postgres-snapshot-at-first-read` | `postgres__mvcc` | A repeatable-read transaction sees a commit made after its `BEGIN` but before its first read. |
| `postgres-write-skew-ser`, `postgres-write-skew-rc` | `postgres__mvcc` | Serializable fails the second commit with 40001; read committed commits both. |
| `postgres-connections-and-drop` | `postgres__database` | 25001, the connection limit (53300), a freed slot, 55006, `WITH (FORCE)`, 3D000. |
| `postgres-ddl-lock-timeout`, `postgres-ddl-gets-lock` | `postgres__ddl-lock` | A reader queued behind a waiting `ALTER TABLE` is served when the DDL times out, or after the DDL commits. |

The wrong variants and what refutes them:

- `sqlite-check-wrong-checkpoint-ignores-readers` (a checkpoint always copies the whole WAL) diverges on `sqlite-snapshot-checkpoint`: the real checkpoint during the read reports itself incomplete.
- `postgres-check-wrong-readers-jump-queue` (a reader is granted whenever no exclusive lock is held) diverges on `postgres-ddl-gets-lock`: the real DDL gets its lock when the first reader commits, which the variant cannot predict while it has let the second reader in.

What the traces cannot reach: power loss (a harness cannot cut a disk's power; the fsync claims rest on the model and SQLite's documented guarantees), the volume moving between hosts, asynchronous-replica failover (the local container has no standby), and real durations (the timers are events; `recorded.json` keeps the measured waits as observations only).
