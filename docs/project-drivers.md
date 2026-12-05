# Project drivers: `exegra regen` and `exegra conform`

Two drivers keep a project's code and its stored Spec IR in step and check that they agree. They hold no
project knowledge: everything about a project (where its files are, which are lifted, which are hand-written,
which tests to run) is in one JSON **project config**, and everything about a language is behind a **target
plugin** they call through a small interface. The TypeScript plugin ([plugins/typescript.md](plugins/typescript.md))
is the first target.

```
exegra regen   --project <config> [--check] [--watch]
exegra conform --project <config> [--checks a,b] [--files <list>] [--strict] [--report <file.json>] [--markdown <file.md>]
```

Each prints one JSON line on stdout and writes progress to stderr. Exit codes: 0 ok, 1 failed (or, with
`--check`, something would change), 2 usage.

## The project config

A JSON file. Paths in it are relative to the file, globs are relative to `root` and use `**`, `*`, `?` and
`{a,b}` over `/`-separated paths.

```json
{
  "exegraProject": "1.0.0",
  "plugin": "ts",
  "root": ".",
  "spec": "spec",
  "profile": "profile",
  "packs": "packs",
  "state": ".exegra",
  "areas": [
    { "name": "core", "include": ["packages/core/src/**/*.ts"], "exclude": ["**/*.test.ts"] },
    { "name": "web", "include": ["packages/web/src/**/*.{ts,tsx}"] }
  ],
  "foreign": ["packages/web/src/vendor/**"],
  "derived": [{ "files": "**/package-lock.json", "tool": "npm-install" }],
  "ignore": ["**/dist/**"],
  "differential": [
    { "name": "core tests", "cwd": "packages/core", "command": ["node", "--test", "--test-reporter=tap"], "areas": ["core"] }
  ],
  "conform": { "checks": ["roundtrip", "spec", "validate", "census", "unlifted", "differential"], "strict": false }
}
```

| key | required | meaning |
|---|---|---|
| `exegraProject` | yes | the config schema version, `1.0.0` |
| `plugin` | yes | the target plugin id (`ts`) |
| `root` | no (`.`) | the source tree |
| `spec` | no (`spec`) | the stored spec: one module and sidecar per generated file at its source path, plus `manifest.tsv` and `census.json` |
| `profile`, `packs` | no | the plugin's profile and binding-pack directories (for `ts`, see the plugin page) |
| `state` | no (`.exegra`) | scratch space and reports (`reports/unlifted.json`, `reports/UNLIFTED.md`); keep it out of version control |
| `areas` | `areas` or `files` | named groups of generated files: `{name, include: [glob], exclude?: [glob]}`. A file belongs to the first area that includes it and does not exclude it. Reports total by area. |
| `files` | `areas` or `files` | a list file (one path per line, `#` comments) naming the generated files exactly. With it, `areas` only name each file's area and the tree is not walked for generated files. |
| `foreign` | no | globs of hand-written files: never lifted, held in the manifest by hash |
| `derived` | no | `{files: glob, tool}`: files a named tool writes, held by hash like foreign files |
| `ignore` | no | globs never walked |
| `differential` | no | test commands for the differential check: `{name, command: [argv], cwd?, areas?}`; `cwd` is relative to `root`, `areas` limits which files are swapped in |
| `encoding` | no (`compact`) | how stored modules are written: `compact` (docs/ir-compact.md) or `canonical` JSON; either is read |
| `conform` | no | default `checks` and `strict` for `exegra conform` |

`node_modules`, `.git`, the spec and the state directories are never walked. A file under `foreign` or
`derived` is never generated, even when an area includes it.

## The generation gap

Every path the project tracks has exactly one producer, recorded in `<spec>/manifest.tsv`:

```
# exegra-manifest 1
# context <hash>
# path	producer	source	spec	markers
packages/core/src/money.ts	ts	<sha256/32 of the source>	<sha256/32 of its spec files>	0/0
packages/web/src/vendor/analytics.ts	hand	<sha256/32>	-	-
```

- A **generated** file (producer = the plugin id) is owned by its spec: its source can be written back from
  the stored module and sidecar byte for byte. The row holds the hash of both sides so regen can tell which
  one changed.
- A **hand** (`foreign`) or **derived** file stays as itself; the spec refers to it and never copies it. The row
  holds its hash only. A changed hash is drift: regen lists it and takes the new hash; conform lists it and,
  with `--strict`, fails.
- `markers` is the count and byte size of the file's unlifted regions (below).
- `context` hashes what decides lift output besides the file itself: the plugin's code, the profile, the
  packs, the stored encoding and the generated file set. When it changes, every generated file is lifted again.

## `exegra regen`

One pass compares every generated file's source and spec hashes with the manifest and does only what changed:

| source | spec | action |
|---|---|---|
| changed | same | **lift**: the edit is taken back into the spec (a generation-gap edit). Unlifted regions that grew, shrank, moved or appeared are reported as marker drift with the byte growth. |
| same | changed | **lower**: the spec is written out as source, then lifted back; a spec edit the source cannot spell comes back in canonical form and is listed under `canonicalised` |
| changed | changed | **conflict**, unless the edited spec already lowers to the edited source |
| missing | present | **lower**: a checkout that holds only the spec gets its sources back |
| missing | missing | the file is gone: its row is dropped |
| same | same | nothing, unless the context changed |

Files that import a lifted or lowered file are lifted again too, because their lift reads its types (the
plugin decides what "imports" means). A path that leaves the generated set has its spec files removed.
Lifts run in a scratch directory first; a file that fails to lift keeps its old spec and manifest row, so the
next pass tries it again.

`--check` plans without writing anything and exits 1 when anything would change. `--watch` runs a pass, then
another on every change under `root` or `spec` (debounced), and prints one JSON line per pass.

## `exegra conform`

| check | passes when |
|---|---|
| `roundtrip` | every generated file, lifted afresh into `state/conform/spec` and lowered, comes back byte for byte |
| `spec` | the stored spec lowers to every source byte for byte, every generated file has a manifest row and spec files, and no row names a file outside the set (hand and derived drift fails only with `--strict`) |
| `validate` | every freshly lifted module and every stored module, with its sidecar, passes the plugin's validator (for `ts`: Exegra's `validateModule` and `validateSpelling` with the packs) |
| `census` | always; reports tier lines (`neutral`, `library-bound`, `foreign`, `unrepresented`) per file and per area, and the share of lines the spec models |
| `unlifted` | always, or with `--strict` when no stored file drifts; reports every marker of the fresh lift by kind, area and reason, and the files whose markers differ from the stored spec's |
| `differential` | each configured command, run with the lowered files written over the sources, has the same per-test outcomes as without (compared both ways); the sources are restored |

`--files <list>` limits the checks to some generated files. The JSON report (`--report`) is

```json
{ "report": "exegra-conform", "version": "1.0.0", "plugin": { "...": "the plugin's version()" },
  "project": "exegra.project.json", "files": 5, "ok": true, "seconds": 10,
  "checks": { "roundtrip": { "ran": true, "ok": true, "summary": "...", "pass": ["..."], "fail": [{ "file": "...", "why": "..." }] },
              "census": { "totals": {}, "byArea": {}, "perFile": {} },
              "unlifted": { "totals": {}, "byKind": {}, "byArea": {}, "byReason": {}, "drift": [], "markers": { "<file>": [{ "id", "kind", "syntax", "hash", "bytes" }] } },
              "...": {} } }
```

and `--markdown` writes a one-table summary with every failing file.

## Unlifted markers

A marker is code a spec points at instead of holding as meaning:

```json
{ "id": "u-b06ce17c6af3", "kind": "gap.unraised", "reason": "nested or rest destructuring",
  "ref": { "path": "packages/core/src/pricing.ts", "syntax": "u-539d504cb812", "hash": "<sha256/32 of the text>", "bytes": 30 },
  "lines": 1 }
```

`syntax` is the plugin's stable anchor inside the file. For `ts` the markers are the `gap.*` ops (their text
is in the sidecar), foreign items and recorded unrepresented regions, anchored by uid. Drift between two
marker sets of one file sorts them into unchanged, edited (same anchor, new hash), moved (new anchor, same
text), removed (anchor and text gone: deleted, or lifted into meaning) and added.

## The target interface

A plugin module, registered by id in `src/project/targets.js`, exports:

| export | what |
|---|---|
| `id`, `version()` | the plugin id and a JSON-able version (implementation, commit, IR) |
| `fingerprint()` | a hash of the code that decides lift and lower output |
| `specFiles(file)` | the spec files that hold one source file, relative to the spec directory |
| `open({root, profile, packs, files, encoding})` | a session over a project; `encoding` is how its lifts write stored modules; `files` is the whole generated set, which a lift may need (for `ts`: program roots, so lifting a few files gives the same uids as lifting all) |

and the session:

| method | what |
|---|---|
| `lift(files, outDir, log)` | lift files into `outDir`; `{files: [{file, ok, why?}], rows: {file: censusRow}}` |
| `lower(specDir, file)` | the source text a stored file lowers to |
| `validate(specDir, files)` | `{file: [finding text]}` |
| `markers(specDir, file)` | the file's markers |
| `specContent(specDir, file)` | optional: a file's spec as text independent of its encoding; a lowered spec edit is `canonicalised` only when this changes on the lift back (without it, when the bytes do) |
| `dependents(changed, all)` | files of `all` whose lift reads a changed file |
| `differential(files, {cwd, command})` | run the command with lowered files swapped in: `{ok, swapped, compared, changed, ...}` |
| `censusDocument(rows)` | the census document over rows keyed by file |

The drivers call nothing else, so another language's plugin plugs in by implementing these.

For `ts`, a lift does not depend on the working directory: default type roots are found from each tsconfig's
directory, or from the profile's `typeRootsFrom` (plugin page) to reproduce a spec lifted elsewhere.
