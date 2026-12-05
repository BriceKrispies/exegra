# The TypeScript target plugin

`src/plugins/typescript/` lifts TypeScript and TSX files to stored Spec IR modules (container 1.2.0,
[spec-ir.md](../spec-ir.md)) with spelling sidecars, and lowers them back byte for byte through the
pinned formatter. It is the plugin of spec-ir.md section 12.3, ported from an earlier private
translator (EX-73). This page is the port's plan, the command contract and the list of what is
still open.

## Commands

Every command prints one JSON line on stdout and writes progress to stderr. Exit codes: 0 ok, 1
failed, 2 usage. Paths are absolute or relative to the working directory; output is written only
under `--out`.

| Command | What it does |
|---|---|
| `exegra ts lift --root <dir> --files <list> [--profile <dir>] [--packs <dir>] --out <spec-dir> [--encoding compact\|canonical] [--max-ir-bytes <n>]` | Lifts the files listed in `<list>` (paths relative to `--root`, one per line). Writes `<path>.ir.json` (compact by default, [ir-compact.md](../ir-compact.md)) and `<path>.spelling.json` per file, mirroring the source paths, and `census.json`. Each tsconfig group is lifted in its own process. The result's `ir` reports stored bytes per code line and the modules over `--max-ir-bytes` (default 2,000,000; 0 turns it off). Exit 1 if any file fails to lift or is over the threshold. |
| `exegra ts lower --spec <spec-dir> [--profile <dir>] [--packs <dir>] --out <dir>` | Writes one source file per stored module at its original relative path, byte-exact. Reads either IR encoding. |
| `exegra ts version` | `{"implementation": "exegra-ts", "commit", "ir", "typescript"}`. |
| `exegra ts census --root <dir> --files <list> [--profile] [--packs] [--out <rows.json>] [--max-ir-bytes <n>]` | Lifts, lowers and compares every file; per file and per top-level statement, whether it round-trips and the reason when it does not, and the compact IR's bytes (`irBytes`, `irBytesPerLine`). The summary (tiers, gaps, library use by pack and op, UI raising, stored IR size) goes to stderr. Exit 1 if a module's IR is over the threshold. |
| `exegra ts swap --root <dir> --files <list> [--profile] [--packs] [--cwd <dir>] -- <test command>` | The test-swap hook: writes the unformatted lowered text of every byte-exact file over its source, runs the test command, compares per-test outcomes with an unswapped run in both directions, and restores the sources. `-- --vitest` runs a vitest suite with its JSON reporter. |
| `exegra ts mine --root <dir> --files <list> [--packs] --out <profile.json>` | Mines a profile document (the compressor's rules and binding tables) from the files. |
| `exegra ts snapshot --spec <spec-dir> [--rev <rev>] [--out <file.json>]` | Derives from a spec directory the plugin wrote (at a git revision, or the working tree) its schema snapshot, route table and query shapes (spec-ir.md 8.4). |
| `exegra ts migrate --spec <spec-dir> --from <rev> [--to <rev>] [--out <file.json>]` | The migration intent between the schema snapshots of two revisions (`--to` absent: the working tree), as a `struct.data.migration` op. |

All JSON the plugin writes is canonical (keys sorted at every level, two-space indent, LF line
endings and a trailing newline), except stored modules, which are in the compact encoding unless
`--encoding canonical` is given. That encoding is canonical too: one text per module.

A `.spelling.json` is a spelling schema 1.1 sidecar, `{spelling, module, profile, ext}`, naming the
profile as `<id>@<version>` and carrying the plugin's own sidecar (full, or sparse when the profile
asks for it) under `ext["ts:sidecar"]`.

`census.json` holds one row per file in the form of `census()` in `src/core/spec-ir.js` (lines per
tier, `modelled`, `thinWrapper`, `assumed`, `total`), plus the import lines the plugin scores beside
the module's units, and totals over the rows:

```json
{ "census": "exegra-spec-ir", "ir": "1.2.0",
  "files": { "src/model.ts": { "lines": { "neutral": 50, "library-bound": 0, "foreign": 0, "unrepresented": 1 },
                               "modelled": 50, "thinWrapper": 0, "assumed": 0, "total": 51,
                               "imports": { "neutral": 1, "library-bound": 0 } } },
  "totals": { "files": 1, "lines": { "...": 0 }, "modelled": 50, "thinWrapper": 0, "assumed": 0, "total": 51,
              "imports": { "...": 0 }, "withImports": 52 } }
```

A file's lift does not depend on which other files are lifted with it: each tsconfig group is lifted
in its own process, each file with a fresh checker over the group's parsed sources (union order
follows the checker's type numbering), and well-known-symbol member names (and the uids born from them) are taken
without TypeScript's symbol id. A program is rooted at the group's listed files plus the profile's
`programRoots` under the same tsconfig, sorted, because declaration order decides some member uids.

## Inputs: profile and packs

The plugin bakes in no project. A project gives it two directories.

**`--profile <dir>`**: spelling schema 1.1 profile documents (spec-ir.md 10.3), read in name
order. What the plugin reads beyond the schema sits under `ext`:

- `ext["ts:project"]`: `internalPackages` (specifier prefixes that name the project's own
  workspace packages, treated like relative imports), `sheets` (`[{files, sheet}]`: the stylesheet
  whose classes a source path's `className` strings resolve against, relative to `--root`),
  `formatters` (`[{files?, version, config?, cwd?, strip?}]`: the biome version per path pattern,
  with either a `biome.json` to format against or `cwd`, the project directory to run biome in so
  its own configuration and whatever that references apply; `strip` removes that directory's prefix
  from the path), `programRoots` (a list, or a file of paths one per line, that programs are rooted
  at), `typescriptLib` (where TypeScript's lib files are named in uids, relative to `--root`;
  without it they are named where the plugin's TypeScript is installed), and `sidecar` (`full`, the
  default, or `sparse`).
- `ext["ts:compressor"]`: the sparse-sidecar compressor's tables, as `ts mine` writes them
  (`rules`, `entrySpelling`, `defaultVia`, `dead`). A mined document on its own, without the
  schema keys, is read as these tables too.

Without a profile the formatter is biome 2 with `src/plugins/typescript/biome.default.json`. A
profile's top-level `formatter` (`{name: "biome", version, config}`) applies when it names no
`ts:project` formatters.

**`EXEGRA_TS_PROJECT`**: a machine-local settings file of the `ts:project` form, read after the
profile directory; each field it gives replaces the profile's, and relative paths in it are relative
to the file. It holds what a shared profile should not: absolute formatter directories, a program
root list, the TypeScript lib location a set of stored uids was made with.

**`--packs <dir>`**: binding packs as data, read after the default packs in
`src/plugins/typescript/packs/`, in name order; a later entry with the same key replaces an earlier
one. Two forms are read.

Exegra binding pack documents (spec-ir.md 9.3, `{pack, version, plugin: "ts", package, entries}`)
carry the plugin's data under `ext`: `ext["ts:bindings"]` the hand-written entries
(`[{symbol, op, means?, ...}]`; `symbol` is `<package>|<qualified name>`, or the qualified name of a
host symbol) and `ext["ts:generated"]` the generated entries already named (`[{symbol, op}]`), so a
symbol's op is the same whatever batch or order files are lifted in. A plugin document,
`{plugin: "ts", aliases, opaque}`, marks its directory as a complete set: the default entries,
aliases and opaque ops are dropped (their origin routing is kept) and the directory's packs are read
after it.

The plugin's source form, which the default packs use, is keyed by symbol and also says which
packages a pack takes:

```json
{ "pack": "lib.ts.sql", "origins": ["mini-sql"], "aliases": {},
  "entries": { "mini-sql|eq": { "op": "equals" },
               "mini-sql|select": { "op": "select", "means": "struct.query.select", "fidelity": "exact" } } }
```

- `host: true` marks a pack of host runtime symbols, keyed by qualified name without a package
  (`Array.map`, `URL.new`); its `origins` are runtime type packages (`@types/node`).
- Other entries are keyed `<package>|<qualified name>`. `origins` lists the packages (or
  prefixes ending in `/`) whose symbols the pack takes; a package no pack names gets
  `lib.ts.<package>`.
- An entry is `{op, means?, fidelity?, domain?, args?, region?, attrs?, fixed?, drop?, guard?, why?}`.
  `guard` is the evidence a domain means needs at the call site, as data: `{"string-arg": i}`,
  `{"regex-arg": i}`, `{"literal-arg": [i, value]}`, `{"only-string-arg": i}`, or the long form
  `{kind, arg?, value?, count?, of?}` with kinds `string-arg`, `regex-arg`, `literal-arg`,
  `arg-count` and `all`.
- Every library symbol no entry covers gets a generated entry without `means`.

The default packs are generic: ECMAScript (`10-es`), the web platform (`11-web`, with the URL
and Date means), Node and Bun runtime types, and public libraries (drizzle-orm, postgres, elysia,
zod, OpenTelemetry, React).

## Schema, query and route means

The default packs lift a drizzle-style table and query builder and an Elysia-style router to neutral
IR (spec-ir.md 8.4), so one lift serves both the round trip and a model of the schema and the routes:

- `20-drizzle-orm`: table, namespace and enum builders to `struct.data.record`, `namespace` and
  `enum` (the table or enum name taken as an attribute when it is a literal); column builders to
  `struct.data.field @type @column`; column modifiers to `struct.data.constraint @kind`,
  `struct.data.key` and `struct.data.reference`; table entries to `struct.data.index` (with `@step`
  for `on`, `where`, `using`), checks, keys, foreign keys and policies; query builder calls to
  `struct.query` chain ops, comparison and boolean helpers to `struct.query.cmp`, `and`, `or`,
  `is-null`, `in`, `like`, orderings to `struct.query.sort`; a transaction to
  `cap.persist.rel.transaction`. The `sql` template stays the opaque raw fragment.
- `22-elysia`: the router to `struct.http.module`, route methods to `struct.http.route @method`,
  `group` to a `struct.http.module @group`, guards and lifecycle hooks to
  `struct.http.middleware @kind`, request-context reads to `cap.http.serve.request-part @part`;
  `t.*` schemas to `cap.json.schema` as before.

The library's types (tables, columns, builders, the database handle) lift as abstract
`persist.rel.*` types, like the router's `http.serve.*`, so a declaration typed by them is not
foreign. An entry's `attrs` index may be a list of candidates, the first literal winning, so one entry
serves a static call (`pgTable.withRLS("t", ...)`) and a receiver call (`schema.table.withRLS("t", ...)`).
A call whose arguments fall outside its means (a non-literal table name, a spread) stays the
pack's library op. A project whose packs directory is a complete set (a plugin document) takes these
entries by listing them in its own packs.

`exegra ts snapshot` and `exegra ts migrate` read the result back: `snapshot.js` gathers the stored
modules of a spec directory, from the working tree or from `git show` at a revision, and the names
their sidecars spell, and calls the IR-generic derivations.

## Layout

| Module | What it holds |
|---|---|
| `index.js` | The plugin descriptor, `liftFiles`, `lowerSpec`, canonical JSON, `version` |
| `cli.js` | `exegra ts ...` (wired from `cli/exegra.js`) |
| `config.js`, `origin.js`, `project.js`, `lines.js` | Run settings, where a symbol is declared, programs per tsconfig, the code-line rule |
| `lift/lifter.js`, `lift/module.js` | The lifter: expressions, statements, bindings, written types, top level, line attribution; the low imperative stage is its private op form |
| `lift/ui.js`, `lift/css.js` | Components, hooks, JSX and styles as `struct.ui`; class names against a stylesheet |
| `convert.js` | The raise from the private ops to stored 1.2 (`To11`) and back (`From11`), with a losslessness check |
| `catalogue.js`, `bindings.js`, `packs.js` | Registries over spec-ir.js, pack loading, generated entries |
| `pipeline.js`, `driver.js` | One module: lift, raise, validate, score units, the sidecar; the UI layer's per-statement fallback |
| `lower/lowerer.js`, `lower/ui.js` | Stored module and sidecar to text through the TypeScript printer |
| `format.js` | The pinned formatter (biome 2.4.16 and 1.9.4), cached |
| `spelling/profile.js`, `sidecar.js`, `settle.js`, `mine.js` | Profile rules and features, sparse sidecars (compress and expand), the formatter fixpoint, mining |
| `census.js`, `swap.js`, `mine-files.js` | The census, the test-swap hook, `ts mine` |
| `snapshot.js` | A spec directory, at a revision or in the working tree, to its schema snapshot, route table, query shapes and migration intent |
| `profile-dir.js` | Reading a profile directory |
| `target.js` | The plugin behind the project drivers' target interface ([project-drivers.md](../project-drivers.md)) |

## Inventory of the source translator

Every module of the translator was classified. Generic code was ported with its logic unchanged
(converted from TypeScript to JavaScript by the TypeScript transpiler, then its imports and project
hooks rewritten); project knowledge became profile settings or packs.

| Source part | Verdict | Where it went |
|---|---|---|
| Lifter, module lifter, lowerer | generic, ported | `lift/lifter.js`, `lift/module.js`, `lower/lowerer.js` |
| UI lifter and lowerer, style checks | generic, ported | `lift/ui.js`, `lower/ui.js`, `lift/css.js`; the stylesheet and the files it applies to became `ts:project.sheets` |
| Raise to the stored form and back | generic, ported | `convert.js` |
| Registries, packs, binding entries | generic code ported; entries became data | `catalogue.js`, `packs.js`, `bindings.js` (loader); the entry tables and symbol aliases became `packs/*.json`; guard functions became guard data |
| Pipeline and per-file driver | generic, ported | `pipeline.js`, `driver.js` |
| Spelling profile, sparse sidecars, mining | generic, ported | `spelling/` |
| Spelling measurement over named areas | the fixpoint loop is generic; the areas are project data | `spelling/settle.js`; area lists left behind |
| A mined profile document | project data, left behind | a project supplies its own (`ts mine`) |
| Corpus census and summary | generic, ported | `census.js`; the denominator file and its areas left behind (the caller gives the file list) |
| Test swap | generic, ported | `swap.js`; package paths and test commands are arguments |
| Formatter driver | generic, ported | `format.js`; per-area biome roots became `ts:project.formatters` |
| Workspace package prefixes treated as internal | project data | `ts:project.internalPackages` |
| Code-line counting rule | generic, ported | `lines.js`; the repository's bucket and area classification left behind |
| Fixed trial file lists and their programs | project data, left behind | |
| Earlier IR generations (pre-1.1 lift, 1.1 trial packs, first prototype) | obsolete | not ported |
| The model compiler: schema, operation and surface importers and generators | replaced (EX-85): the table builder, query builder and router lift through binding means to neutral IR, and the schema, routes, query shapes and migration intent are derived from the store; what remains of it is one repository's own conventions over literal records | the default packs' means, `lift/lifter.js` (library types as abstract capability types), `core/relational-snapshot.js`, `snapshot.js` |
| The incremental regeneration frame over that model, its manifest, residue store and edit suite | the frame's generic pieces: incremental per-file regeneration, the generation-gap manifest, unlifted markers | `exegra regen` ([project-drivers.md](../project-drivers.md)) |
| The conformance runner (API, schema, wire and trace checks between two trees) and its probes and boundary recorder | project-specific: bound to one repository's servers, database bootstrap and test preloads | left behind; the generic checks (round trip, spec, validation, census, unlifted markers, differential tests through the test swap) are `exegra conform` with a project config ([project-drivers.md](../project-drivers.md)) |
| Reports, scorecards and result documents | project evidence | left behind |

## Open

- The golden comparison with the source translator (lift, lower, round trip, validate) is run
  outside this repository, with its project settings in an `EXEGRA_TS_PROJECT` file.
- Sparse sidecars use the compressor's own tables, not schema 1.1 deviations; a UI module whose
  sparse sidecar does not settle keeps its full sidecar.
- The low stage is the lifter's private op form, not the `low.*` dialects; types and effect rows
  wait on EX-70 and EX-71.
- No differential runs under the Lean model yet.

## Candidate improvements (not made, to keep output identical)

- Name TypeScript's lib files in uids by file name alone, so uids do not depend on where TypeScript
  is installed; `typescriptLib` exists to reproduce uids made the current way.
- Generated pack entries are named in the order symbols are met, with a hash suffix on a clash, so
  an entry's op can depend on which files were lifted before; naming by symbol alone would fix it.
- `Date.now()` is a host symbol without an entry (`DateConstructor.now`); a means to
  `cap.time.now` belongs in the ECMAScript pack.
- `programFor` reads a tsconfig without its file name, so type roots (and the packages `types` names) resolve
  from the working directory, and a lift depends on where it runs; passing the config file name would fix it,
  and change uids of members declared in type packages.
- The stored module's `path` drops the file extension; keeping it would let `lower` work without
  the sidecar file name.
