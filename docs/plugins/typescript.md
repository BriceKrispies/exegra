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
| `exegra ts lift --root <dir> --files <list> [--profile <dir>] [--packs <dir>] --out <spec-dir>` | Lifts the files listed in `<list>` (paths relative to `--root`, one per line). Writes `<path>.ir.json` and `<path>.spelling.json` per file, mirroring the source paths, and `census.json`. |
| `exegra ts lower --spec <spec-dir> [--profile <dir>] [--packs <dir>] --out <dir>` | Writes one source file per stored module at its original relative path, byte-exact. |
| `exegra ts version` | `{"implementation": "exegra-ts", "commit", "ir", "typescript"}`. |
| `exegra ts census --root <dir> --files <list> [--profile] [--packs] [--out <rows.json>]` | Lifts, lowers and compares every file; per file and per top-level statement, whether it round-trips and the reason when it does not. The summary (tiers, gaps, library use by pack and op, UI raising) goes to stderr. |
| `exegra ts swap --root <dir> --files <list> [--profile] [--packs] [--cwd <dir>] -- <test command>` | The test-swap hook: writes the unformatted lowered text of every byte-exact file over its source, runs the test command, compares per-test outcomes with an unswapped run in both directions, and restores the sources. `-- --vitest` runs a vitest suite with its JSON reporter. |
| `exegra ts mine --root <dir> --files <list> [--packs] --out <profile.json>` | Mines a profile document (the compressor's rules and binding tables) from the files. |

All JSON the plugin writes is canonical: keys sorted at every level, two-space indent, LF line
endings and a trailing newline. `census.json` holds, per file and in total, the lines per tier, the
modelled lines and the total, the shape of `census()` in `src/core/spec-ir.js`:

```json
{ "ir": "1.2.0", "files": { "src/model.ts": { "lines": { "neutral": 51, "library-bound": 0, "foreign": 0, "unrepresented": 1 }, "modelled": 51, "total": 52 } },
  "lines": { "neutral": 145, "library-bound": 36, "foreign": 0, "unrepresented": 1 }, "modelled": 142, "total": 182 }
```

Lifting assigns uids from the checker; the member names of well-known symbols
(`__@iterator@<n>`) carry TypeScript's symbol ids, so two lifts agree when each runs in a fresh
process with the same files and compiler options.

## Inputs: profile and packs

The plugin bakes in no project. A project gives it two directories.

**`--profile <dir>`**: spelling schema 1.1 profile documents (spec-ir.md 10.3), read in name
order. What the plugin reads beyond the schema sits under `ext`:

- `ext["ts:project"]`: `internalPackages` (specifier prefixes that name the project's own
  workspace packages, treated like relative imports), `sheets` (`[{files, sheet}]`: the stylesheet
  whose classes a source path's `className` strings resolve against, relative to `--root`),
  `formatters` (`[{files?, version, config, strip?}]`: the biome version and `biome.json` per path
  pattern; `strip` removes the directory the project runs biome from), and `sidecar` (`full`, the
  default, or `sparse`).
- `ext["ts:compressor"]`: the sparse-sidecar compressor's tables, as `ts mine` writes them
  (`rules`, `entrySpelling`, `defaultVia`, `dead`). A mined document on its own, without the
  schema keys, is read as these tables too.

Without a profile the formatter is biome 2 with `src/plugins/typescript/biome.default.json`.

**`--packs <dir>`**: binding packs as data, read after the default packs in
`src/plugins/typescript/packs/`, in name order; a later entry with the same key replaces an earlier
one. A pack file is the plugin's source form of a binding pack (spec-ir.md 9.3), from which the
registered packs are generated:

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
  `{"regex-arg": i}`, `{"literal-arg": [i, value]}`, `{"only-string-arg": i}`.
- Every library symbol no entry covers gets a generated entry without `means`.

The default packs are generic: ECMAScript (`10-es`), the web platform (`11-web`, with the URL
and Date means), Node and Bun runtime types, and public libraries (drizzle-orm, postgres, elysia,
zod, OpenTelemetry, React).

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
| `profile-dir.js` | Reading a profile directory |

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
| The model compiler: schema, operation and surface importers and generators, the incremental regeneration frame over that model, its manifest, residue store and edit suite | project-specific: built around one repository's data model and generators | left behind; the regeneration frame's generic pieces (cached queries, token lens, anchored residue) are a candidate for a later port |
| The conformance runner (API, schema, wire and trace checks between two trees) and its probes and boundary recorder | project-specific: bound to one repository's servers, database bootstrap and test preloads | left behind; the plugin's conform hook is the test swap |
| Reports, scorecards and result documents | project evidence | left behind |

## Open

- The golden comparison with the source translator (lift, lower, round trip, validate) is run
  outside this repository. Choices the contract leaves open that affect bytes: the sidecar written
  (full by default), the file order (list order, programs per tsconfig), and the project settings
  of the profile (stylesheet, internal packages, formatter).
- Sparse sidecars use the compressor's own tables, not schema 1.1 deviations; a UI module whose
  sparse sidecar does not settle keeps its full sidecar.
- The low stage is the lifter's private op form, not the `low.*` dialects; types and effect rows
  wait on EX-70 and EX-71.
- No differential runs under the Lean model yet.

## Candidate improvements (not made, to keep output identical)

- Name well-known-symbol members by symbol name, not by TypeScript's symbol id, so lifts are
  deterministic across processes and file orders.
- Generated pack entries are named in the order symbols are met, with a hash suffix on a clash, so
  an entry's op can depend on which files were lifted before; naming by symbol alone would fix it.
- `Date.now()` is a host symbol without an entry (`DateConstructor.now`); a means to
  `cap.time.now` belongs in the ECMAScript pack.
- The stored module's `path` drops the file extension; keeping it would let `lower` work without
  the sidecar file name.
