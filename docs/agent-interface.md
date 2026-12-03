# Agent interface

Exegra's command line for AI coding agents. It is a structured interface to the same
semantic model and transaction pipeline the UI uses. There is no separate agent data
model, and no command edits specification text directly.

## Invocation

```
node cli/exegra.js <command> [args] [--project <name>] [--specs <dir>] [--pretty]
```

- `--project` defaults to `exegra`.
- `--specs` defaults to `<repo root>/specs`, resolved from the location of the CLI file.
- `--pretty` indents the JSON by two spaces. The default is one compact line.
- stdout carries exactly one JSON document. Human-oriented notes go to stderr.

## Envelope

Success:

```json
{ "ok": true, "command": "list", "project": "exegra", "semanticHash": "3f9a0c1e2b4d6a", "result": [] }
```

Failure:

```json
{ "ok": false, "command": "apply", "project": "exegra",
  "error": { "code": "revision.stale", "message": "..." }, "diagnostics": [] }
```

- `semanticHash` is present when the command read a project. It is the hash of the
  specification as it is on disk after the command. `projects`, `ops` and `help` omit it.
- On a failure, `result` is also present for `validate` and `verify`, which report their
  findings even when they fail.
- Diagnostics are serialised as `{code, severity, message, entityId, line, column}`.
  `entityId`, `line` and `column` are `null` when unknown.
- Entities are serialised as `{id, kind, owner, label, source: {line, column}, data}`.
  `list` omits `data`.

## Exit codes

| Code | Meaning |
|---|---|
| 0 | `ok: true` |
| 1 | The command failed (`ok: false`). Includes validation errors, stale hashes, rejected operations, failed verification. |
| 2 | Usage error: unknown command, missing or invalid argument. The JSON error document is still printed. |

Error codes starting with `usage.` mean exit 2. Other codes mean exit 1.

## Commands

Every example result is abbreviated.

### `projects`
```
node cli/exegra.js projects
```
```json
{"ok":true,"command":"projects","project":"exegra","result":[{"name":"exegra","title":"Exegra"}]}
```

### `project`
Registers, removes and lists linked projects, so a script (a continuous-integration job in another repository) can say "treat this spec file as project `strata`" in one command. Nothing else is written, and the specification is never touched.
```
node cli/exegra.js project add strata --spec ../strata/specs/platform.jsonc --product ../strata/specs/products
node cli/exegra.js project remove strata
node cli/exegra.js project list
```
- `project add <name> --spec <file> [--product <file or directory>]... [--force]` writes `specs/<name>/project.jsonc` as `{"spec": ..., "products": [...]}` with every path stored relative to the project directory and forward slashes (so the specs directory and the files must be on one drive). Paths on the command line are relative to the working directory. The spec must be a readable `.jsonc` file and every product a readable `.jsonc` file or directory, or nothing is written. It refuses with `project.exists` when `specs/<name>/project.jsonc` exists (replace it with `--force`) or when the directory keeps its own `spec.jsonc`, and with `name.invalid` for a name that is not a project name (`a-z 0-9 - _`, starting with a letter or digit, at most 64 characters). The envelope's `project` is the name given.
- `project remove <name>` deletes `project.jsonc`, and the directory when it is then empty; a layout, recorded results or history stay. It refuses with `project.not-found` when the name is not a registered link.
- `project list` returns `[{name, title, spec, products}]`; `projects` returns names and titles only.

### Inline projects
`validate`, `list`, `show`, `deps`, `contracts`, `claims`, `evaluate`, `gaps`, `plan-delete`, `simulate`, `prove`, `integrity`, `prove-integrity` and `readiness` accept the project inline instead of `--project`: `--spec <file>` and any number of `--product <file or directory>`, relative to the working directory. Nothing is registered or written, there is no layout and no recorded results, and the envelope's `project` is `null`.
```
node cli/exegra.js validate --spec specs/platform.jsonc --product specs/products
```
`--spec` with `--project`, or `--product` without `--spec`, is a usage error; commands that write (`apply`, `generate`, `verify`, ...) do not take the options.

### `validate`
Returns `{errors, warnings, gaps, diagnostics}` as counts and the full list. `ok` is true only when there are no errors. With errors, the command fails with `validation.failed`.
```
node cli/exegra.js validate
```
```json
{"ok":true,"command":"validate","project":"exegra","semanticHash":"…","result":{"errors":0,"warnings":0,"gaps":3,"diagnostics":[…]}}
```

### `list [--kind <kind>] [--owner <id>]`
Entities in declaration order, without `data`.
```
node cli/exegra.js list --kind component
```
```json
{"ok":true,"command":"list","project":"exegra","semanticHash":"…","result":[{"id":"client","kind":"component","owner":null,"label":"Client","source":{"line":12,"column":7}}]}
```

### `show <id>`
The entity with `data`, plus `ownedEntities`, `referencedBy` (`[{from, via}]`). Components also get `relationships` (`[{id, kind, direction, other}]`), `children` and `ancestors`.
```
node cli/exegra.js show semantic-core
```
```json
{"ok":true,"command":"show","project":"exegra","semanticHash":"…","result":{"id":"server","kind":"component","data":{"name":"Server","category":"logical"},"ownedEntities":["server-api"],"referencedBy":[{"from":"client-calls-server","via":"to"}],"relationships":[{"id":"client-calls-server","kind":"calls","direction":"in","other":"client"}],"children":[],"ancestors":[]}}
```

### `get <id> [<id> ...]`
Targeted read. Prints the named entities, in the order given, so an agent never has to open the specification text.
```
node cli/exegra.js get core-independent-of-ui transactions
```
Each result is `{id, kind, owner, label, source: {file, line, column}, data, refersTo: [{path, target, line}], referencedBy: [{from, path, line}]}`. `data` is the declaration as written; `refersTo` lists the entity's outbound references by property path, `referencedBy` the inbound ones; both come from `model.refs`. An unknown id fails with `entity.unknown`. The example above, on the Exegra specification, prints 11,022 bytes, against a specification of 1.33 MB.

### `find [--kind K] [--where prop=value]... [--refers-to ID] [--referenced-by ID] [--text "..."] [--fields a,b] [--limit N]`
Targeted search. Every filter given must hold.
- `--kind`: entity kind. `--where prop=value` (repeatable): a property of the declaration, dotted paths allowed (`implementation.status=manual`), equal to the value as text; for an array, any element.
- `--refers-to ID`: entities holding a reference to ID. `--referenced-by ID`: entities that ID refers to.
- `--text`: case-insensitive substring of any string in the declaration.
- `--fields a,b`: data fields (dotted paths) to print; without it only id, kind, label and source are printed. `--limit N` defaults to 100.

Result: `{total, returned, truncated, entities: [{id, kind, label, source, fields?}]}`.

### `refs <id | uid | entity/member>`
The references of one element, by identity ([model-and-format.md](model-and-format.md#identity-and-spelling)). For an entity: `{id, identity: {uid, site, recorded}, outbound: [{path, target, targetUid, line}], inbound: [{from, fromUid, path, line}]}`, the references `model.refs` holds with the uid of the other side. For a member, named by its uid or its site (`order/fields/total`): `{id, identity, inbound: [{from, path, asKey?}], mentions: [{from, path, text}]}`, the structured references a rename of it rewrites and the texts that only mention it.

### `identities [--under <entity or site>] [--recorded]`
Every element with its uid, its site, its kind (`record`, `record.fields`, ...), its name and its spellings: `{total, elements: [{uid, site, kind, name, recorded, forms, targets}]}`. This is the table a generator or an importer reads to name elements by identity.

### `unlifted`
The lifting backlog ([model-and-format.md](model-and-format.md#generation-gap-realisation)): `{total, kinds: [{kind, count, reasons: [{reason, count, markers: [{id, at, slot, anchor}]}]}], raw: {count, slots: [{at, slot}]}}`, kinds and reasons by count. `raw` lists the code texts still held in slots that accept a marker. Changes nothing.

### `revisions`
Replays the recorded revisions ([model-and-format.md](model-and-format.md#revisions)): `{revisions: [{id, steps: [{step, op, element, site, effect}]}], problems: [{revision, step, reason}], current, unrecorded?}`. `site` is where the element is now (null once removed); `unrecorded` lists the steps from where the revisions end to the current schema. Changes nothing.

### `revise [--id <id>] [--from <spec file>] [--description <text>] [--write] [--label <text>]`
The revision from where the recorded revisions end (or from the schema of the specification `--from` names) to the current schema: `{revision: {id, description?, steps}, effects: [{step, op, element, effect}], empty, applied?}`. Fails with `revise.replay` when the recorded revisions do not apply. `--write` appends it to `revisions` through `apply` (`applied` is the apply result); an empty revision is never written.

### `drift [--ledger <file>] [--root <dir>] [--scan <dir,...>]`
Checks the realisation ledger (default `specs/<project>/ledger.json`) against the specification and the working tree under `--root` (default the current directory): `{ledger, entries, findings: [{code, severity, message, path?, entry?}], errors, warnings}`. The ledger rules are errors and fail the command (`drift.ledger-invalid`, with the result); drift of a listed file, a hand file or an unlifted anchor, and with `--scan` a file no entry claims, are warnings.

### The guard
`tools/spec-guard.js` is a Claude Code PreToolUse hook, wired in `.claude/settings.json` with the matcher `Read|Edit|Write|MultiEdit|Grep|Glob|Bash`. It reads the hook JSON on stdin, exits 2 with the reason on stderr to refuse and 0 silently to allow.
- Refused: Read, Edit, Write and MultiEdit of a specification file or a part file of a manifest specification; a Grep whose path or glob names one; shell commands that print or edit one (`cat`, `type`, `Get-Content`, `head`, `tail`, `less`, `sed`, `grep`, redirections).
- Allowed: a Read of at most 60 lines from the top (the header comment), any other file, a repository-wide Grep, `node cli/exegra.js ...`, and scripts that use `jsonc-parser`.
- Every refusal names `get`, `find` and `refs` for reading and `apply --dry-run`, then `apply`, for editing.

### `deps <id> [--direction out|in] [--transitive] [--kinds a,b]`
Dependencies of a component. Default: `out` (what it depends on), direct only. Without `--kinds`, only relationship kinds flagged as dependencies are followed.
```
node cli/exegra.js deps composition-root --transitive
```
```json
{"ok":true,"command":"deps","project":"exegra","semanticHash":"…","result":[{"id":"server","via":"client-calls-server","depth":1}]}
```

### `contracts [<componentId>]`
All contracts, or the contracts bound to a component through its ports and relationships.
```
node cli/exegra.js contracts session
```
```json
{"ok":true,"command":"contracts","project":"exegra","semanticHash":"…","result":{"component":"server","bindings":[{"contract":"request-contract","via":"server-api","role":"provider"}],"contracts":[{"id":"request-contract","kind":"contract","data":{…}}]}}
```

### `claims [--status <status>]`
Evaluated claim results, each with the claim's `statement` and `kind`, its `check` and `grounding`, and the sentences and lists behind them in `strength` ([claims-and-evidence.md](claims-and-evidence.md#check-strength-and-grounding)); a trace claim also carries `negatives` (each declared negative run: `scenario`, `faults`, `violated`, `outcome`, `stepIndex`, `explanation`). `--status` is one of `verified`, `supported`, `violated`, `inconclusive`, `not-evaluated`.
```
node cli/exegra.js claims --status violated
```
```json
{"ok":true,"command":"claims","project":"exegra","semanticHash":"…","result":[{"claimId":"no-direct-db","kind":"structural","method":"no-relationship","status":"violated","explanation":"…","counterexample":{"summary":"…","entities":["…"]},"statement":"The client never calls the database directly.","evidence":[]}]}
```

### `evaluate [<claimId>]`
One claim, or all claims. Returns `{results, summary}`; each result carries `check`, `grounding` and `strength`, as in `claims`. A violated claim is a finding, so the command still succeeds with `ok: true`.
```
node cli/exegra.js evaluate core-dependencies-acyclic
```
```json
{"ok":true,"command":"evaluate","project":"exegra","semanticHash":"…","result":{"results":[{"claimId":"no-direct-db","status":"violated","…":"…"}],"summary":{"total":1,"verified":0,"supported":0,"violated":1,"inconclusive":0,"not-evaluated":0}}}
```

### `gaps`
Unspecified or inconsistent things, grouped: `diagnostics` (warnings and gaps), `unknowns` (`[{component, text}]`), `unevaluatedClaims` (ids with status `not-evaluated`), `undeclaredRealisation` (components with no `implementation` declaration).
```
node cli/exegra.js gaps
```
```json
{"ok":true,"command":"gaps","project":"exegra","semanticHash":"…","result":{"diagnostics":[…],"unknowns":[{"component":"server","text":"…"}],"unevaluatedClaims":["…"],"undeclaredRealisation":["client","server"]}}
```

### `ops`
The operation protocol: each operation of `OPERATIONS` with `type`, `doc`, `params`, `preconditions`, `effects`, `persistence` and `semantic`. `exegra ops` is the authoritative version; the summary below may lag behind it.
```
node cli/exegra.js ops
```

### `apply [--file <ops.json> | --ops '<json>'] [--expect-hash <hash>] [--dry-run] [--label <text>]`
Applies one operation or an array of operations. Operations come from `--file`, from `--ops`, or from stdin when neither is given.

```
node cli/exegra.js apply --expect-hash 3f9a0c1e2b4d6a --ops '{"type":"SetProperty","id":"server","property":"name","value":"Order server"}'
```
```json
{"ok":true,"command":"apply","project":"exegra","semanticHash":"…","result":{"revision":4,"semanticHashBefore":"3f9a0c1e2b4d6a","semanticHashAfter":"…","semanticChanged":true,"affected":["server"],"written":["spec"],"dryRun":false}}
```

Result fields: `revision`, `semanticHashBefore`, `semanticHashAfter`, `semanticChanged`, `affected` (entity ids), `written` (`spec` and/or `layout`), `dryRun`.

Failure codes:
- `revision.stale`: `--expect-hash` does not match. Nothing was applied.
- `validation.failed`, `entity.unknown`, `id.duplicate`, and other operation codes: the transaction was rejected. `diagnostics` says why. Nothing was written.
- `write.conflict`: the file changed on disk after it was read. Nothing was written, or only the spec was written when the layout conflicted (the message says which).

With `--dry-run` the transaction is fully validated and nothing is written. The envelope's `semanticHash` is then the hash before the command.

### `admit [--file <ops.json> | --ops '<json>'] [--label <text>] [--write] [--accept <code[,code...]>]...`
Decides whether a change set (a list of operations, as for `apply`) may be folded into the specification. It evaluates the specification before, applies the operations to an in-memory copy through `Project.apply` (the same preconditions, validation and integrity ratchet as `apply`), evaluates the result, and reports the difference and a verdict. It writes only with `--write`, and only when the verdict is `admitted`; a rejected change never writes. The file is written as `apply` writes it (`--label` becomes the history label).

```
node cli/exegra.js admit --project exegra --ops '[{"type":"CreateRelationship","id":"r-web-db","kind":"calls","from":"web","to":"db"}]'
```
```json
{"ok":false,"command":"admit","project":"shop","error":{"code":"admit.rejected","message":"Rejected: admit.claim-regressed (c-no-direct). Nothing was written."},"diagnostics":[],"result":{"verdict":"rejected","reasons":[{"code":"admit.claim-regressed","id":"c-no-direct","before":"verified","after":"violated","message":"Claim \"c-no-direct\" moved from verified to violated."}],"diff":{"claims":{"changed":[{"id":"c-no-direct","before":"verified","after":"violated","direction":"worse","explanation":"Relationship \"r-web-db\" leads from \"web\" to \"db\", although no relationship was to exist."}],"added":[],"removed":[]},"validation":{"errors":{"new":[],"resolved":[]},"warnings":{"new":[],"resolved":[]}},"readiness":{"new":[],"resolved":[]},"integrity":{"new":[],"resolved":[]}},"counts":{"changedClaims":1,"regressedClaims":1,"addedClaims":0,"removedClaims":0,"…":"…"},"transaction":{"accepted":true,"affected":["r-web-db"],"semanticChanged":true},"semanticHashBefore":"…","semanticHashAfter":"…","written":[]}}
```

The envelope is `ok: true` with exit 0 when admitted. When rejected it is `ok: false` with code `admit.rejected` and exit 1, and `result` still holds the full report (as `verify` does with `verify.failed`).

Result fields: `verdict` (`admitted` or `rejected`), `reasons`, `transaction` (`accepted`; `code`, `message` and `diagnostics` when refused), `diff` (null when the transaction was refused), `counts` (`before` and `after` per side, and the number of changed, regressed, added and removed claims and of new and resolved validation errors, warnings, readiness gaps and integrity violations), `acknowledged`, `pendingRealisation`, `semanticHashBefore`, `semanticHashAfter`, `written`. The diff has `claims` (`changed` with `before`, `after`, `direction` and the evaluator's explanation after; `added` with status; `removed`), `validation` (`errors` and `warnings`, each `new` and `resolved`), `readiness` and `integrity` (each `new` and `resolved`; a violation is the rule id, its severity and the counterexample bindings) and `privilege` (`added`: each capability a role, grant, delegation or token scope gained; `removed`: each capability taken away, informational). Every list is sorted by id. Claims are evaluated exactly as `evaluate` does, with the project's recorded results.

Whether a claim regressed is decided in Lean (`Exegra.Verdict.isRegression`, formal/Exegra/Verdict.lean) over the status tuple each claim carries (`verdict`: strength, subject, open assumptions, freshness): a move is a regression unless the new status is at least the old one in the status order, so a fall to a lower or incomparable strength, a new open assumption, a change of subject or a loss of freshness is `admit.claim-regressed`. Every claim the change removes is `admit.claim-removed`. Both sides read the recorded results against the same current stamps ([claims-and-evidence.md](claims-and-evidence.md#freshness-of-recorded-facts)).

Admitted only when all of these hold; every failing one is listed in `reasons`, not only the first:

| Reason code | Meaning |
|---|---|
| `admit.transaction-refused` | The transaction was refused (unknown operation or id, a failed precondition, `validation.failed`, `integrity.violated` by an error rule, and so on). The reason carries `transactionCode`, `message` and `diagnostics`. |
| `admit.claim-regressed` | An existing claim moved to a worse status (`id`, `before`, `after`), `not-evaluated` included. |
| `admit.claim-removed` | Acknowledgeable. A claim that was `proved`, `verified`, `supported` or `model-holds` is removed by the change (`id`, `before`). |
| `admit.new-error` | A validation error the specification did not have before. |
| `admit.new-violation` | A violation of an integrity rule of any severity (`id` is the rule, with its `counterexample`) that did not exist before. |
| `admit.new-claim-weak` | A claim the change creates is not `verified` or `proved` (`id`, `status`), where a model method could decide it (see Pending realisation). Not acknowledgeable. |
| `admit.requirement-without-milestone` | A new requirement that is realised by code names no `milestone` (`id`, `status`). Not acknowledgeable. |
| `admit.privilege-change` | Acknowledgeable. `change: "capability-added"`: a role, grant, delegation or token scope gained a capability (`entity`, `kind`, `level` and `holders` where it has them, `capability`; a new entity gains all its capabilities). `"no-max-duration"`: a new or changed grant or delegation has no `maxDuration`. `"max-duration-longer"`: a `maxDuration` grew (`before`, `after`). |
| `admit.guarantee-weakened` | Acknowledgeable, with `before` and `after`. `"copy-freshness-looser"` / `"copy-erasure-looser"`: a new or changed copy class has a bound longer than the tightest other class of the same record (durations compared in nanoseconds across units; bounds that are not times are skipped). `"retention-changed"`: a retention's `keepFor`, `until`, `then`, `fields` or `archiveTo` changed, or it was removed. `"integrity-rule-changed"`: a rule's `rule`, `statement` or `severity` changed, or it was removed. `"claim-changed"`: a claim's `statement` or `evaluate` changed, or it was removed. |
| `admit.claim-vacuous` | A claim the change creates cannot fail on a correct model: its check is `holds-by-construction` or `restated-scenario` (`id`, `check`, `grounding`, `acknowledgeable: true`). |
| `admit.claim-single-trace` | A claim the change creates is decided only by running hand-written scenarios, with no exploration and no refinement: check `single-trace` (`acknowledgeable: true`). |
| `admit.claim-self-contained` | A claim the change creates reads nothing of the platform: grounding `self-contained`, its behaviors anchored to no refined behavior, record, contract event or anchored behavior (`acknowledgeable: true`). |
| `admit.theorem-weakened` | The change weakens the theorem of a `lean-theorem` claim, decided in Lean (`Exegra.Impact.weakening`) between the check recorded before the change and the check after it: the theorem is gone, its axioms gained a member, its `about` set changed, or its statement hash changed and the claim names no `supersedes` theorem of type new statement → old statement that passes the Lean gate (`weakening`: `removed`, `axioms-gained`, `about-changed`, `statement-changed`). Acknowledged only by `--accept <claim id>`, never by its code. |

The last three come from the strength of the claim ([claims-and-evidence.md](claims-and-evidence.md#check-strength-and-grounding)) and are raised for claims the change creates only; one claim can have several. They are acknowledgeable like the reasons above.

Reasons that carry `acknowledgeable: true` are decisions, not failures. `--accept <code>` (repeatable, or comma separated) acknowledges every reason with that code: it no longer blocks admission and is listed in `result.acknowledged`. A code that no reason carries is ignored. Accepting a code whose reason is not acknowledgeable (`admit.claim-regressed`, `admit.new-error`, `admit.new-violation`, `admit.new-claim-weak`, `admit.requirement-without-milestone`, `admit.transaction-refused`) fails with `admit.not-acknowledgeable` and exit 1; fix the change instead.

**Pending realisation.** `admit.new-claim-weak` applies to claims Exegra can decide when they are written: those of a method in `CLAIM_METHODS` other than `external-evidence` (structural, data-model, integrity, lean-theorem, state, temporal, metric and refinement methods). A new claim realised by code, which only executed evidence or a tool such as Concordance can settle, is a requirement whose method Exegra does not evaluate, a claim whose method the vocabulary declares in `verificationMethods`, or one of `external-evidence`. Such a claim that names a `milestone` and is `not-evaluated` or `inconclusive` for lack of evidence is admitted and listed in `pendingRealisation` (`id`, `kind`, `method`, `milestone`, `status`). Without a milestone, a requirement is `admit.requirement-without-milestone` and another code-realised claim stays `admit.new-claim-weak`. A code-realised claim already `supported` is admitted without being listed.

**Change sets.** `--change <file>` takes a change set `{ops, files}` instead of `--ops`: the operations, and the repository files the change touches (Lean sources, tests, measurement files). The result then also has `impact.remark` (the claims the change re-marks, as `impact` computes them) and, as for every admission, `guaranteeChanges`: each change of what a claim guarantees, apart from the diff (`claim`, `change`: `statement`, `evaluate`, `added`, `removed` or `theorem-statement`, with `before` and `after`).

### `mutate [--seed <n>] [--count <n>] [--operator <name>[,...]] [--scope <id>[,...]] [--claims] [--record]`

A mutation score for the checks and the claims. The behaviour operators change one transition that is not `faultOnly`: `drop-guard`, `negate-guard`, `drop-transition` (guard `false`), `drop-effect` (one `set`), `drop-emit`, `drop-timer` (a timer or delayed emit), `drop-cancel`, `shift-delay` (doubled or halved) and `swap-emits`. The others break a specification in generic ways: `drop-ref` (a reference is removed: a list loses the element, a single reference is unset), `widen-auth` (a contract loses `roles`, `requires`, `policies`, `tenantPolicies` or `stepUp`, or its scheme becomes `anonymous`), `widen-exposure` (a local or internal contract becomes public), `drop-error` and `drop-precondition`. A seeded sample (default seed 1, 40 mutants taken in turn from each operator; `--count 0` runs every candidate) is applied one mutant at a time through `Project.apply`, and each mutant that commits is undone. A mutant is killed when the transaction is refused with an error the specification did not already have (validation, readiness under `system.generation`, the integrity ratchet), or with `--claims` when a positive claim (proved, verified, supported, model-holds) is no longer positive. The result gives `score` (killed over mutants), per operator the mutants and kills, `killedBy` (the codes and how many mutants each refused) and every survivor with its operations, so a survivor can be replayed with `admit` or turned into a rule. A survivor is a breakage nothing refuses: either a missing integrity rule or claim, or a change that is harmless. `refused` counts the mutants validation refused, `killedByClaim` those a claim killed, `unreached` committed mutants no positive claim reads. With `--claims`, `--scope` or `--record` only the claims a mutant can change are evaluated again (the impact graph, and footprints) and theorem checks are read once; the result adds `perClaim` (`mutants`, `killed`, `refused`, `kills`: mutant id to the status the claim fell to, `survivors`), `claimEvaluations` and `wallMs`. `--scope` restricts the mutants to what the ids name (a behaviour, transition, scenario, claim, component or other entity). `--record` merges the per-claim result into `specs/<project>/mutation/results.json`, which makes a claim whose mutants all survived read `weak` ([claims-and-evidence.md](claims-and-evidence.md#model-mutation)). Changes nothing in the specification; always exits 0.
```
node cli/exegra.js mutate --project exegra --scope visual-edit-flow --count 0 --record
```

### `impact --change <change.json>`
The claims a change set re-marks: those that depend on an entity its `ops` add, change or remove, on an entity it names in `entities`, or on a file it names in `files`, through the dependency graph of src/core/impact.js (a claim depends on the assumptions it cites, an assumption on the claim that `discharges` it, a claim on the entities its `evaluate` names, a scenario on the behaviours it runs, a claim on its evidence, test evidence on its test file and the files its run covered, a `lean-theorem` claim on its theorem, the theorem on the declarations its statement uses and their files, measurement evidence on its files). Decided in Lean (`Exegra.Impact.impacted`). `result`: `remark`, `guaranteeChanges` (as in admit) and `changed` (the changed nodes). Changes nothing.
```
node cli/exegra.js impact --project exegra --change change.json
```

### `plan-delete <id>`
What a cascade delete would remove (`entities`), repair (`repairs`) and what depends on it (`dependents`). Changes nothing.
```
node cli/exegra.js plan-delete hash-binding
```
```json
{"ok":true,"command":"plan-delete","project":"exegra","semanticHash":"…","result":{"entities":["client","client-calls-server"],"repairs":[],"dependents":[]}}
```

### `replay-edits --file <capture.json>`

Check the replies to two overlapping conditional edits of one record and an independent read of the stored value after both decisions. Run from the Exegra checkout:

```sh
node cli/exegra.js replay-edits --project exegra --file capture.json
```

The selected specification supplies the `two-session-edit-race` scenario. The checker runs its simultaneous requests in both serial orders. The first scenario payload represents the first submission in `attempts`, and the second represents the second submission. Each payload supplies a distinct symbolic value. This capture matches the order `["alice", "bob"]`.

```json
{
  "format": "exegra-edit-history", "version": 1, "complete": true,
  "scope": {"tenant": "news", "record": "article-1"}, "base": "7",
  "attempts": [
    {"id":"alice","tenant":"news","record":"article-1","base":"7","value":"Spring"},
    {"id":"bob","tenant":"news","record":"article-1","base":"7","value":"Summer"}
  ],
  "observations": [
    {"kind":"reply","attempt":"bob","outcome":"conflict"},
    {"kind":"reply","attempt":"alice","outcome":"accepted"},
    {"kind":"stored","tenant":"news","record":"article-1","revision":"8","value":"Spring"}
  ]
}
```

The collector identifies each browser's own attempt and reads the record after both decisions. It supplies observations in capture order and sets `complete` only if observation covered the whole run. A witnessed transport loss can supply `{"kind":"reply-lost","attempt":"alice"}`. The stored revision and base are opaque strings. A successful write changes the revision. Product-specific revision arithmetic, isolation and external effects require their own observations and checks.

`result.verdict` is `compatible` when an order explains the observations, `incompatible` when the observations eliminate both orders, and `inconclusive` when evidence is incomplete. On a divergence `observationIndex` identifies the first unexplained observation, starting at zero. Only `compatible` exits successfully. The result is conditional on both edits being eligible, aiming at the same base, overlapping and being the only writers during capture.

### `replay <scenarioId | behavior,behavior,...> --trace <file.jsonl> [--event-map <file.json>] [--bound N] [--open]`

Replays a trace recorded outside Exegra (JSON Lines of `{time, event, payload?, states?}`) through the behaviours of the scenario, or of the listed behaviours, one recorded event at a time. The result has `trace` (`file`, `digest`, `rows`, `replayed`, `skipped`), `verdict` (`replays` or `diverges`), `first` (the first divergence: `index`, `event`, `time`, `kind`, `explanation`), every divergence and the outputs still awaited. The digest is what a `replays` claim or a trace workload names. Changes nothing. See [claims-and-evidence.md](claims-and-evidence.md#replay-claims).

### `simulate <scenarioId> [--faults a,b] [--level <abstraction>=abstract|members|finest,...] [--steps]`
Runs a scenario and checks the claims that apply to its trace. `--faults` replaces the scenario's own fault list. `--steps` includes the full `steps` array. The result also names the scenario's behavioural `cut` and its `environment` report, and lists every delivered event that an omitted element would receive without an environment assumption as a `scenario.environment-unassumed` entry of `diagnostics`. `--level` runs regions at another level than the scenario declares, given here or in the scenario and never by a view; the replacement is reported as `atLevels` ([composition.md](composition.md)). When the scenario has contract events (events with a `contract` and a `role`), `checks` also holds their automatic conformance checks and `requestLog` lists them as request-log lines (see [simulation.md](simulation.md#contract-events-in-a-trace)).
```
node cli/exegra.js simulate visual-edit-flow
```
```json
{"ok":true,"command":"simulate","project":"exegra","semanticHash":"…","result":{"scenarioId":"basic-exchange","faults":[],"outcome":"quiescent","stepCount":4,"final":{…},"checks":[]}}
```


### `simulate --contract C --state WORLDSTATE [--input JSON] [--as PRINCIPAL] [--tenant T]`

Run one request to a derived contract that loads from the store (a store derivation, [model-and-format.md](model-and-format.md#store-derivations-and-world-states)) against a world state, on the Lean request step (`req.run`, docs/request-simulation.md): admission, inputs, the derivation with its need and retry loops, the generic commit and the response. `--input` is a JSON object of the inputs by name; the tenant is the contract's `tenantInput` when the input carries it, else `--tenant`. The result holds `outcome` (`ok` with `response`, `refused` with `phase` and `why`, or `error` with the contract `error`), `admission`, `rounds` (needs and loaded rows), `conflicts`, `proposed` and `committed` writes, `commitError`, `queued` (events and calls, not dispatched), `storeChanged`, `store` and `tree`; the tree is also printed on stderr. A request that cannot be simulated at all (an unknown contract or world state, a contract that is not a store derivation, a world state that breaks a record rule) is the error `simulate.request`.
### `trace <scenarioId> [--faults a,b] [--out <file>]`
The complete trace. With `--out`, the trace is written as stable JSON (sorted keys, two-space indent) to that file, relative to the current directory. The result is then `{written, stepCount}` with `written` as the absolute path.
```
node cli/exegra.js trace visual-edit-flow --out ./trace.json
```
```json
{"ok":true,"command":"trace","project":"exegra","semanticHash":"…","result":{"written":"C:\\dev\\exegra\\trace.json","stepCount":4}}
```

### `generate [--all] [--write]`
Runs `generateAll` from `src/core/generate/index.js`. Generation is deterministic: the same model and recorded evidence give the same bytes. Each file is reported with its `bytes` and `sha256`, so an agent can check reproducibility. `--all` is accepted; generation always covers everything. `--write` also stores the files under the project's `generated/` directory and reports `written`.
```
node cli/exegra.js generate
```
```json
{"ok":true,"command":"generate","project":"exegra","semanticHash":"…","result":{"files":{"report.md":{"bytes":2310,"sha256":"…"}}}}
```

### `traceability`
Compares each component's declared `implementation.modules` with the files on disk. Returns `{checkedModules, missingModules, unclaimedFiles, claimedFiles, multipleOwners, errors}`. A module ending in `/` claims every file beneath it. The surface is `src/`, `cli/` and `tools/` (`.js`, `.json`, `.css`, `.html`), the Lean sources under `formal/` (`.lean`), the Rust sources under `engine/` (`.rs`), plus `index.html` and `vite.config.js` (`tools/surface.js`). Each declared module path is a module element; a surface file covered by two module elements (two components declaring it, or a directory and a file inside it) is the error `traceability.multiple-owners`, and the command fails.
```
node cli/exegra.js traceability
```
```json
{"ok":true,"command":"traceability","project":"exegra","semanticHash":"…","result":{"checkedModules":12,"missingModules":[],"unclaimedFiles":["tools/old.js"],"claimedFiles":40,"multipleOwners":[],"errors":[]}}
```

### `extract [--check]`
Runs the static extractor (`tools/extract.js`) over the implementation surface and writes `specs/<project>/extracted/facts.json`: per file its sha-256 digest and its imports (JavaScript static imports, re-exports, dynamic imports marked `dynamic`, `require` and builtins; Lean `import` lines; Rust `mod` and `use`), each resolved to the file it names or marked external, with the extractor's `id` and `version`. A fact is a function of the file bytes (line endings normalised) and the extractor version. The project reads the file as data: the model carries one `imports` relationship per pair of module elements the extracted imports connect, with provenance `extracted`, so extracted imports are witnesses of the derived interactions at every cut. With `--check` nothing is written and the command exits 1 when the file does not describe the tree (`extract.stale`). Static structure only.

### `reconcile [--observed <facts file>]`
Reconciles the declared relationships with the extracted facts (`reconcile.static-declared-redundant`, `reconcile.static-declared-unwitnessed`, `reconcile.static-direction`, `reconcile.static-kind`, all warnings: inside the surface a static dependency is derived from the code, not declared; an extracted dependency with no declared counterpart is not reported) and, with `--observed` naming a fact file written by `node tools/observe.js <recording.json>`, with a recorded session: `reconcile.observed-undeclared` (an observed interaction between components with no declared relationship) and `reconcile.not-observed` (a declared runtime interaction the recording does not show; not observed is not false). Runtime wiring is never flagged for being unextracted.

### `derive [--cut <id>] [--hierarchy <id>] [--depth N | --expand a,b | --finest] [--coarsen <kinds>|all]`
The derived architectural model at a cut ([model-and-format.md](model-and-format.md#elements-hierarchies-facets-and-cuts), "The derived model at a cut"): `blocks` (with `implicit` blocks for the facts of opened elements), `interactions` (key, from, to, kind, class, lifted, sorted `witnesses`, `summary`, `footprint`), `fibres`, `boundaries`, `interfaces` (derived groups and the declared ports they match), `connectors`, `contracts` (realisation paths with flagged hops), `realisations` and `diagnostics`. `--coarsen` relabels each kind to its nearest listed ancestor kind, or with `all` to the kinds directly under `interacts-with`. An ill-formed cut fails with `cut.invalid`. No renderer code is loaded.

```sh
node cli/exegra.js derive --project exegra --cut l1
```

### `coherence [--cut <id>]`
Structure-behaviour coherence (V5, `src/core/coherence.js`). The command derives the message interactions from the behaviors alone: an event emitted by a behavior whose subject is element X and consumed by a behavior whose subject is another element Y is a message from X to Y (`messageInteractions`, exported so other checks can reuse it as a validity condition). No event owner or interface is needed.

Every message must be witnessed by a relationship of message class between the same two elements: a kind whose taxonomy moves control or data (invokes, notifies, data-flow, reads, writes, observes, composes and the kinds under them; not imports or plain depends-on), in either direction because a response runs against an invocation, or a connector-mediated pair. At a cut, where the two elements lie in different blocks, the derived interaction between the blocks must have among its witnesses such a relationship between X and Y themselves. A coarse edge that exists only over a different witness is reported with status `different-witness` and the base relationships that make it; it is never accepted as coherence. A message whose ends lie in one block is internal to it and is counted, not checked.

Without `--cut` the result is `{ok, messages, levels, unwitnessed}`: the base, every hierarchy at its finest cut and every declared cut each with `findings`, and `unwitnessed` listing each message once (event, emitting and consuming behavior, elements) with the cuts that report it. With `--cut` it is the one cut's `{ok, cut, hierarchy, messages, internal, unplaced, findings}`. A finding carries the event, `emitter`, `consumer`, `from`, `to`, `cut`, the blocks at that cut, `status` (`unwitnessed` or `different-witness`) and a `message`.

```sh
node cli/exegra.js coherence --project exegra
node cli/exegra.js coherence --project exegra --cut l1
```

### `boundary-contracts`
Contract conformance at boundaries (V7, `src/core/coherence.js`). A relationship that declares a `contract` must have the events that cross it typed by that contract. The result is `{ok, hops, findings, unmodelled}`: a finding is a hop with status `untyped` (events pass between the two elements and none carries the contract; `events` lists them), and `unmodelled` lists declared hops no behavior exchanges an event over, which cross nothing and do not fail the check. The hops are those of the realisation paths `derive` reports under `contracts`. The in-process hops to the workspace service under `write-file` are typed by the `ws-write` events (`ws-write-conflict` is the contract's `conflict` error and carries that code), and every other contracted hop of the self-specification is typed by its request and response events (WG-5732): the self-specification reports no untyped hop. Where an in-process contract takes an argument a simulated event cannot carry (a `Model`, an operation list), the contract marks that input optional and names the field that stands for it in simulated traces.

```sh
node cli/exegra.js boundary-contracts --project exegra
```

### `decompose --scope <element> [--grain children|leaves|modules] [--source <sources>] [--file <candidates.json>] [--provenance <list>] [--dir-depth N] [--candidate <id>] [--evidence]`
Candidate decompositions of an element (`src/core/decomposition.js`, M7 structural; audit sections 3.10 and 5.3). A **candidate** is a hierarchy over the same elements: a `scope`, a `grain` (the scope's `children`, its `leaves`, or its `modules`) and blocks, each a set of grain elements. Evaluating one never adds, changes or removes a fact, and the semantic hash is the same before and after.

- **Generation** (`--source`, a comma list of `declared`, `directory`, `cycles`, `contracts`, `connectors`, `refinement`; default all): `declared` is the grouping the logical hierarchy gives; `directory` groups components by the directory of their module paths (extracted facts when attached; `--dir-depth` keeps that many path segments, default 2); `cycles` makes each dependency cycle among the grain elements one block; `contracts` and `connectors` make the regions whose mutual facts are not contract-typed, or that meet only through connector elements; `refinement` reads split (a block whose members fall apart), merge (the blocks of a dependency cycle) and move (an element tied more to another block) off each base candidate, the declared one and those given by `--file`. What a source could not produce is listed in `skipped` with the reason, and a candidate that places the elements as an earlier one does is dropped the same way.
- **Data** (`--file`): a JSON list, or `{scope, grain, candidates: [{id, name?, blocks: [{id, members}], rest?}]}`. `rest` names the block that takes every grain element no block lists, and `placedByRest` reports which it took. A block whose members are exactly `[its id]` is that element. `tests/fixtures/decomposition/semantic-core-audit.json` holds the audit's two groupings of `semantic-core`.
- **Validity.** Each candidate runs the conditions of one registry (`VALIDITY_CONDITIONS` in `src/core/decomposition.js`): V1 well-formed partition (laminar, covering, no overlap, no unknown or misplaced member, no colliding block id), V2 witnessed coarse facts, V3 interface agreement, V4 kind preservation, and the behavioural conditions, which read the candidate's blocks as the composites of a cut: V5 every message between two blocks is witnessed structurally by a relationship of message class between the two elements themselves (a path through a declared connector, publishes then subscribes, counts; a coarse interaction that exists only over another witness is `message.different-witness`), V6 where a block is an element that declares abstract behaviour, the abstraction refines its members (`refinement.counterexample` with the scenario and events, or `refinement.unchecked`); where no block declares any, V6 is `not-applicable` with its reason, listed in `notApplicable`, and is not a pass; V7 every boundary interaction between two blocks that declares a contract has events that cross it typed by that contract (`contract.untyped`); a hop between a block and the outside of the scope is the boundary of the scope, the same for every candidate, and is reported in `detail.outside` and decided by none. A failing condition lists `failures`, each with a `code`, a message and `witnesses`; the later conditions that need it are `skipped` and the candidate is not measured. A condition is added with `registerValidityCondition({id, title, needs, check(ctx)})`; a registry without V5 to V7 lists them in `notEvaluated` and its status is `structurally-valid`, never `valid`.
- **Measurements** of a valid candidate, all deterministic: boundary size, cohesion, coupling between blocks, cycles among blocks by class (static, runtime, both) with the back edges of a layering that minimises them, interface size, contract coverage of the crossing facts and of the block pairs, redundancy (declared facts that duplicate an extracted or another declared fact), and the knowledge-status and provenance mix. `comparison` puts them side by side in the order the candidates were given. Nothing is ranked, scored or accepted: valid is not meaningful, and acceptance is a recorded transaction (`acceptance` describes the components, hierarchy and cuts it would record, as the operations of the transaction, and says it is not applied).
- **Evidence** (`--candidate <id>` for one candidate, `--evidence` for all): per boundary its crossing witnesses, kinds and classes; per cycle its blocks, layering and back edges with witnesses; the interactions no contract covers; the facts that leave the scope.
- `--provenance declared` restricts the fact base to declared relationships (how the audit's figures were computed); without it every relationship counts, extracted imports included.

```sh
node cli/exegra.js decompose --project exegra --scope semantic-core --file tests/fixtures/decomposition/semantic-core-audit.json --provenance declared --candidate audit-second
```

### `accept-decomposition --candidate <id> [--scope <element>] [--grain children|leaves] [--source <sources>] [--file <candidates.json>] [--provenance <list>] [--dir-depth N] [--dry-run] [--label <text>] [--expect-hash <hash>]`
The decision of a person to accept one candidate of `decompose` (the same options generate or read it), recorded as **one transaction**, which is one entry of the undo history: nothing here accepts a candidate on a measurement. The candidate is evaluated first and refused with `accept.not-valid` (and its report) unless V1 to V7 hold, or with `accept.unrecordable` when it regroups module elements (a module element follows its component in every hierarchy). The transaction creates the components the blocks need (parent the scope), the named hierarchy `<candidate id>` (every component where the logical hierarchy places it, the blocks under the scope and holding their members) and two cuts, `<id>-top` (the hierarchy opened down to the scope, which is one block) and `<id>-cut` (the scope opened into the blocks). The application offers the hierarchy and the cuts at once, and a claim stated at a cut evaluates at them (`evaluate <claim> --cut <id>-cut`; a block named by id in a selector stands for everything it holds at the cut). `unrecorded` lists the module elements the candidate placed in blocks that stay with their component (they are blocks of their own at the cut), `emptied` the elements between the scope and the grain whose members all moved. The result lists the operations, the V1 to V7 status of the candidate and the transaction (`--dry-run` writes nothing). `docs/assessment/2026-11-27/scripts/m7-evidence.mjs` runs generate, evaluate and accept on the three fixtures of `tests/fixtures/multiscale-external/`.

### `cut [--cut <id>] [--hierarchy <id>] [--depth N | --expand a,b | --finest]`
A cut of a hierarchy (docs/model-and-format.md, "Elements, hierarchies, facets and cuts"): its blocks, the elements it opens, and its abstraction map, every element at or below the cut to its block. `--cut` names a declared cut; otherwise `--hierarchy` (default `logical`) with `--depth`, `--expand` or `--finest` gives an ad hoc one. With no option it lists the hierarchies and the declared cuts. An ill-formed cut fails with `cut.invalid`.
```
node cli/exegra.js cut --cut l1
```
```json
{"ok":true,"command":"cut","project":"exegra","semanticHash":"…","result":{"cut":"l1","hierarchy":"logical","blocks":[{"id":"semantic-core","kind":"subsystem","elements":60}],"expanded":["exegra"],"map":{"semantic-core":"semantic-core","parser":"semantic-core","module:src/core/parse.js":"semantic-core"}}}
```

### `compose-functions [<functionId>]`
Functional composition along the hierarchy ([model-and-format.md](model-and-format.md#functional-composition)): `attached` (every function with its element), and for each function that declares a composition its `stages` with their signatures, the `derived` signature (the first stage's parameters, the last stage's returns, the error union the stages share), the `declared` one, `holds` and the `problems` (`function.composition-*`). `holds` at the top is false when any composition does not hold; the command still succeeds, the problems are the finding. `validate` reports the same problems as errors.
```
node cli/exegra.js compose-functions --spec tests/fixtures/multiscale-external/compiler.jsonc
```

### `lift-faults [--cut <id>] [--hierarchy <id>] [--depth N | --expand a,b | --finest]`
Fault lifting through realisation and cuts (`src/core/fault-lifting.js`). Each failure mode located at an element or an interaction (`failureMode.target`) with the logical interactions it fails, as the interaction failure its kind causes (`unavailable`: crash, stop, restart, partition, dependency outage, storage loss; `delayed`: delay, slow storage, overload; `lost`, `duplicated`, `reordered`, `corrupted`, `inconsistent`, else `degraded`). Each effect says how: `direct` (the mode is at the interaction, or at an element the interaction crosses the boundary of) or `realisation` (a realisation map, naming it: the mode is at a hop of its path, or at an element of the realisation's hierarchy, such as a host or a zone, that a hop runs through). A relationship that realises another interaction is a realiser, not a logical interaction, so a mode at it reaches only what it realises. Then the lift with the cut (default: finest of the logical hierarchy): `lifted` gives, per derived interaction `from->to:kind`, the failures of its member interactions, and `internal` those inside a block; `unlifted` lists the modes that fail no interaction, with the reason. A deployment-level fault thus appears at the logical level as the interaction failures it causes, at every cut. Lifted keys use the kinds as declared, not coarsened. A pure projection of the specification: nothing is run.
```
node cli/exegra.js lift-faults --spec tests/fixtures/multiscale-external/distributed.jsonc --cut shop-l1
```

### Behavioural composition: `interfaces`, `compose`, `refine`, `environment`, `order-check`, `transfer`
The commands of [composition.md](composition.md):

- `interfaces [<elementId>] [--events]`: per element, its declared interface, the interface inferred from its members' behaviours (inputs, outputs, internal events, observables read from outside), whether they agree (`status`: `declared`, `inferred`, `disagrees`) and the cross-element state reads into it; without an element also every cross-element read and the alternative machines; `--events` lists the interfaces of every event.
- `compose <elementId> --scenario <id> [--faults a,b] [--steps]`: the element's derived behaviour in the scenario, its members composed on the engine with its internal events hidden: `members`, `hidden`, the `boundary` steps and `strength: "exact"`.
- `refine <abstractionId> [--scenarios a,b] [--finest] [--faults a,b] [--dependent a:b,...] [--explore] [--bound N] [--max-states N]`: the refinement check of a declared abstraction against its members: `verdict` (`certificate`, `counterexample` or `unchecked`), `strength` (`conservative`, `explored`, `incomplete`, or null when refuted), and per scenario the `comparison` that certified it (`sequence`, or `commutation`: up to the order of simultaneous steps of events no machine consumes both of; `--dependent` treats pairs as dependent), the step `correspondence` and `stutters`, or the counterexample (`at`, `reason`, `abstractStep`, `concreteStep`, `agreedPrefix`) with an `explanation`. `--explore` adds `explored` per scenario (`engine.refineExplore`: `certificate` with the number of product `states`, `counterexample` with the members' `run` and the `boundary` trace no abstract run shows, or `incomplete`); a counterexample found only by exploring has `reason` `interleaving`.
- `environment [<scenarioId>] [--level ...]`: each scenario's cut and the deliveries to omitted elements, `assumed` or `unassumed`.
- `order-check [<scenarioId>]`: the verdicts of each scenario's claims (and of its claims' negative runs) with the behaviours reversed and in every rotation: `verdictsIndependent`, the `differences`, and the runs whose traces differ up to the order of behaviours.
- `transfer <claimId> --abstraction <behaviorId>`: whether the claim holds at the other level by a preservation rule (`transferred`, `rule`, `reason`).

```
node cli/exegra.js refine workspace-flow --scenarios visual-edit-flow --finest
```
```json
{"ok":true,"command":"refine","project":"exegra","semanticHash":"…","result":{"abstraction":"workspace-flow","members":["persistence-client-flow","dev-server-flow","workspace-disk-flow","workspace-watcher-flow"],"level":"finest","verdict":"certificate","strength":"conservative","runs":[{"scenario":"visual-edit-flow","verdict":"certificate","correspondence":[…],"stutters":[10,11,12,13,14]}]}}
```

### `verify [--skip-browser] [--ingest-only] [--fresh] [--expect-violated a,b] [--accept-change a,b]`
The verification pipeline:

1. Validate.
2. Check traceability.
3. Execute every `test` evidence. Its `ref` is `<test file>` or `<test file>#<name pattern>`. The references run in batches: one `node --test` process per test file for the others, one Playwright run (two workers) for the files under `tests/browser/`, at most two processes at a time. A recorded pass whose covered files are unchanged is reused and marked `obtained: reused` (docs/verification.md). A reference may contain only `A-Z a-z 0-9 _ . / - space # :` (the rule of `src/core/evidence-ref.js`, which `exegra validate` also applies as `evidence.ref-unsafe`), and its file must lie inside the repository. Anything else is recorded as `unsafe reference`, with the reason. A missing file is recorded as `test file not found`. A failure keeps the last 20 lines of output as `detail`. A `ref` written `<alias>:<file>[#<describe> > <name>]` points into a realisation root that `project.jsonc` declares: the root's test commands run once and the outcome (`pass`, `fail` or `not-run`) comes from its JUnit report ([verification.md](verification.md#realisation-roots-code-and-tests-in-other-repositories)).
   A reference passes only when at least one matched test executed and passed and none failed, skipped itself or is a `todo`; one whose matched tests skipped, wholly or in part, is recorded as `not-run`.
4. Write the results to `evidence/results.json` with `ranAt` timestamps and the records stamp of the tree (`stamp`). Results from earlier runs are replaced; an older pass is never kept for a reference that skipped.
5. Re-evaluate the claims with the new results, against the current stamps.
6. Compare the claim statuses with `claimBaseline`, those of the last passing run; a passing run records its own there.

`--fresh` runs every test again instead of reusing the outcomes recorded on the same tree (reuse happens only while the tree stamp matches; see `tests/core/outcome-reuse.test.js`). `--ingest-only` runs no realisation root's test command and reads the JUnit reports already on disk. `--skip-browser` leaves browser evidence unexecuted and records it as `not-run`, unless its earlier result was recorded on the same tree stamp.

`--expect-violated a,b` names claims that are deliberately violated. The command still succeeds when those are the only violations, as long as each keeps the counterexample recorded in the baseline. Unknown ids are rejected. `--accept-change a,b` accepts, for this run, a regression of the named claims against the baseline.

The command fails with `verify.failed` when validation has errors, any executed evidence failed (`not-run` is not a failure), any claim is violated outside `--expect-violated`, or `result.claims.regressions` is not empty: `verify.claim-regressed` (a positive claim now has a lower status, `inconclusive` and `not-evaluated` included), `verify.claim-removed` (a positive claim no longer exists) or `verify.counterexample-changed` (an expected-violated claim's counterexample changed). A failing run keeps the earlier baseline. The failure carries the full report in `result`.

```
node cli/exegra.js verify --skip-browser --expect-violated edits-only-via-transactions
```
```json
{"ok":true,"command":"verify","project":"exegra","semanticHash":"…","result":{"validation":{"errors":0,"warnings":0,"gaps":3},"traceability":{…},"evidence":[{"id":"unit-tests","kind":"test","ref":"tests/core/cli.test.js","outcome":"pass","ranAt":"2026-11-14T10:00:00.000Z"}],"claims":{"summary":{…},"violated":["no-direct-db"],"expectedViolated":["no-direct-db"],"unexpectedViolated":[]}}}
```

### `integrity [<ruleId>] [--rules <file>] [--limit N]`
Evaluates the integrity rules ([integrity-rules.md](integrity-rules.md)): per rule `status` (`holds`, `violated`, `invalid`), `instances`, `vacuous`, `counterexampleCount` and the first `--limit` (default 20) counterexamples as bindings `{variable, entity, kind, line}`. `--rules` adds rules from a JSON array of `integrityRule` entities in memory, without editing the file. Fails with `integrity.violated`, carrying the result, when an error rule is violated or a rule is invalid.
```
node cli/exegra.js integrity closes-agrees-with-resolved-by
```
```json
{"ok":true,"command":"integrity","project":"exegra","semanticHash":"…","result":{"total":1,"holds":1,"violated":0,"invalid":0,"rules":[{"ruleId":"closes-agrees-with-resolved-by","severity":"error","status":"holds","instances":4,"vacuous":false,"counterexampleCount":0,"counterexamples":[],"ms":0.7}]}}
```

### `prove-integrity [<ruleId>] [--rules <file>] [--max-witnesses N] [--timeout S] [--max-candidates N]`
Proves or refutes integrity rules in Lean: per rule `result` (`holds`, `violated` or `incomplete`), the exported `facts` (with the derived `relations` and their `candidates` tuples), the `differential` comparison with the JavaScript evaluator (verdict, witnesses and relation tables), the proof `file`, `theorems`, `axioms` and the times (`evaluateMs`, `exportMs`, `leanEvalMs`, `checkMs`). Each Lean process stops after `--timeout` seconds (default 300), and a rule whose relations have more than `--max-candidates` candidate tuples (default 500) is not sent to the kernel; both give `incomplete` with the reason. `--max-witnesses` is at least 1. Needs Lake. Fails with `integrity.incomplete` when a rule could not be decided.

### `prove <scenarioId> [--bound N] [--max-states N] [--steps]`
Explores every configuration of a scenario within a bound with the verified explorer of the Lean semantics, and checks the state-invariant and temporal claims that list the scenario. Needs `lake`. Its output is not written to `results.json`.

### `markdown [<documentPath>] [--out <dir>]`
Renders the document entities of a specification that holds them (a linked project converted from Markdown). With no argument it lists the document paths; with a path it prints that document; with `--out` it writes every document under the directory.

### `cover-machines [<behaviorId>] [--bound N] [--max-runs N] [--write <dir>]`
Transition and guard-outcome coverage of every shipped implementation machine (or one): `summary`, a `table` row per machine (transitions and guard outcomes covered/total, generated scenarios, open items), the `machines` in detail and the `findings`. What the scenarios leave out is searched for with bounded sequences of the machine's input events (default 12 actions and 5000 engine runs per machine). A transition nothing reaches is `machine.transition-unreachable`, a warning, or an error under `system.generation`, which fails the command with `cover.unreachable`. `--write <dir>` writes the generated scenarios to `<dir>/ops.json` as operations for `apply`. See [Coverage](coverage.md).

### `cover-functions [<functionId>] [--branches]`
Branch coverage of the function examples: `summary` (functions, those with branches, those fully covered, branches covered/total) and per function the branches covered/total, the examples and failing examples, and each uncovered branch with its location. `--branches` lists every branch. Always exits 0; informational only: readiness does not ask for every branch to be taken. See [Coverage](coverage.md).

### `help`
The list of commands with usage and summary.

## The operation protocol

Every change is one operation or an array of operations. An array is atomic: all operations apply, or none do. Each operation is validated against the meta-model, and the resulting model must have no errors. Operations are applied by `Project.apply`, the same call the UI makes.

| Operation | Parameters | Preconditions | Persistence |
|---|---|---|---|
| `CreateEntity` | `kind`, `data` (with a fresh `id`), `owner` (nested kinds), `index` | Known kind; well-formed unused id; owner exists | spec |
| `DeleteEntity` | `id`, `cascade` (default false) | Exists; not the system; nothing refers to it unless `cascade` | spec + layout |
| `RenameEntity` | `id`, `newId` | Exists; `newId` well-formed and unused; not an identity | spec + layout |
| `RenameMember` | `element`, `member` (`fields/total`), `newName` | The member exists; no sibling has `newName`; nothing but the member changes spelling | spec |
| `DeleteMember` | `element`, `member` | The member exists | spec |
| `SetProperty` | `id`, `property` (name, dotted path or array), `value` (`null` removes) | Exists; not `id` | spec |
| `CreateRelationship` | `kind`, `from`, `to`, optional `id`, `label`, `description` | Known relationship kind; endpoints identify components or ports | spec |
| `DeleteRelationship` | `id`, `cascade` | Exists and is a relationship | spec |
| `MovePresentationNode` | `view`, `id`, `x`, `z` or `reset` | Exists; finite coordinates | layout only |
| `AddClaim` | `data` | Well-formed unused id | spec |
| `ModifyClaim` | `id`, `changes` (`null` removes) | Exists and is a claim; `changes` has no `id` | spec |
| `AddState` | `behavior`, `data` | Behavior exists; well-formed unused id | spec |
| `AddTransition` | `behavior`, `data`, `index` | Behavior exists; states and event resolve | spec |
| `ReplaceSource` | `text` | Parses and validates | spec |
| `ReplaceLayout` | `text` | Valid layout document | layout only |

Effects are listed in full by `exegra ops`. A rename records the element's identity before its name changes and returns a `reports` entry `{type: "rename", uid, from, to, spellings: {form or target: [before, after]}, unchanged?, pinned?, rewritten, mentions, handReferences}` in the `apply` result; `handReferences` lists each hand-file reference to the element, `{handFile, path, as, now}`, with the spelling the code should use now. `MovePresentationNode` and `ReplaceLayout` cannot change the semantic hash.

## Optimistic concurrency

1. `exegra validate` returns `semanticHash`.
2. The agent builds its operations against that model.
3. `exegra apply --expect-hash <semanticHash> --ops ...` applies them only if the project still has that hash. Otherwise the result is `revision.stale`, with nothing applied and nothing written.

The hash covers the normalised semantic content. Comments, whitespace and key order do not change it. Layout changes do not change it either.

## One pipeline

The CLI, the UI and any future tool share one path: an operation goes to `Project.apply` in `src/core/project.js`, which validates it and produces a new model, and the changed files are then written by `tools/workspace.js`. There is no command that edits `spec.jsonc` or `layout.jsonc` without going through an operation. The only other write is `evidence/results.json` from `verify`, which records execution results and does not change the specification.

## Future MCP server

`cli/commands.js` exports `runCommand(name, args, options)` and `COMMANDS`. An MCP server can expose each command as one tool. Its arguments map onto the command's positionals and the flags listed in its `usage` string, and its output is the returned envelope. The envelope is already JSON with stable ids and diagnostic codes.

## What the CLI does not do

- It never reports a claim as verified because it exists. A claim's status comes only from a `ClaimResult`, which `evaluate` and `claims` report. `verify` reports that status after recording evidence, and it does not change it.
- It does not execute a claim that has no evidence. Such a claim stays `not-evaluated`.
- It does not write implementation code. `generate` produces artifacts from the model; it does not edit source files.
- It does not commit to git or push.
- It does not run tests on its own. `verify` runs the test evidence the specification names, and `--skip-browser` leaves browser evidence unexecuted (recorded as `not-run`).
