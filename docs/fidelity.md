# Fidelity: modelled quantities against the running system

How a specification states a physical quantity of the system it describes (memory first), how that quantity is bound
to a reading of the running system, how recorded readings are compared with what the model predicts, how model
parameters are fitted on some runs and judged on others, and how a quantity refines across levels of abstraction.
Exegra is the first subject: its self-specification models the heap of its own Lean core, and the worked example
measures the real core running the simulations of Exegra's specifications.

The five parts, in dependency order:

1. **Computed resource units**: a `use`, `acquire` or `release` effect may compute its units from an expression, so
   a demand can depend on the size of what a request carries (bytes of an input, entries of a trace).
2. **Probes**: a `probe` entity binds a modelled quantity (a reading of a resource) to a reading taken from the
   running system, and `exegra measure` records such readings next to the events of a run.
3. **The `measure` divergence**: replaying a recorded run (`exegra replay`) compares each recorded reading with the
   model's prediction at that point of the run.
4. **Fit and hold-out**: `exegra fit` sets a model's to-be-measured coefficients from some recorded runs; the claim
   method `fidelity` judges the model on other runs, through the Lean engine, within a stated tolerance.
5. **Quantity refinement**: a declared abstraction may map one of its resources to resources of its members; the
   refinement check compares their readings at every corresponding boundary step, and the laws that make such checks
   compose level by level are proved in Lean (`formal/Exegra/Quantity.lean`).

## What a result means

A proof is about the model. A fidelity result is about the model against recorded runs of a real system: it says the
model's prediction lay within the stated tolerance of what was measured, on the hold-out runs and the fit runs, for
the build and the inputs that were measured. It never reads *verified* or *proved*. A fidelity claim all of whose
judged runs lie in tolerance is **supported** (the evidence is the measurement file, pinned by digest); one with a
judged run outside tolerance is **violated**, with that run as its counterexample; a missing file, a digest mismatch,
a recording of another build, a run listed both to fit and to hold out, coefficients that are not exactly what the
fit of the fit runs gives (hand-tuned or stale), a model form, fit set or hold-out set other than the pre-registered
one, or fewer judged hold-out runs than the claim needs make it **inconclusive**.

A run is *judged* when it lies inside the range of the fit runs (an extrapolation is reported with its error and
never counted) and, under the excess criterion, when its reading is far enough above the baseline to tell a model
from a constant (section 4). Every result also reports how a constant fitted on the fit runs does on the same judged
runs: a criterion that a constant passes says little about the model.

What it does not give:

- A prediction for inputs outside the measured range: the result states the range of each input over the fit runs,
  and a hold-out run outside it is `extrapolated`: reported, never judged.
- A prediction before the run, when an input is known only after it: the self-specification's heap model reads the
  reply's shape (its JSON `values` and `stringBytes`), so it describes a call after the fact rather than forecasting
  it. Runs whose reply hides their work (metrics-only output) are outside it.
- A statement about another build of the measured code. The build is the link key in
  `src/engine/lean/build-info.json`, a build output that git ignores, so a fresh checkout reads the claim as
  inconclusive until the core is built. The key hashes object names and sizes, not their bytes, so a change to the
  runtime that keeps every object's size would keep the key. The recording is not re-measured on evaluation.
- Anything about readings that are not deterministic beyond the spread the repeats showed, about functions or
  instances that were not measured (only one `engine.run` per fresh instance is), or about the process's memory
  outside the Lean core's allocator.
- Confidence that a small relative error is about the call, under the default criterion: when a fixed part of the
  reading (the Lean runtime's initialisation footprint, about 1.38 MB) dominates, a relative tolerance on the total
  says little about the part that varies. In round 3 a constant passed 718 of the 800 ordinary Strata runs the model
  passed 798 of. The excess criterion (section 4) judges the part that varies, on runs where it is large.
- When the pre-registration was decided. The digests in the claim show their commit in the history; nothing checks
  that the hold-out runs were measured after it.

## 1. Computed resource units

`units` of a `use`, `acquire` or `release` effect is either a literal integer (as before) or `{expr: "<expression>"}`,
an expression of the business expression language over the effect's scope (`event.<field>`, the machine's
variables, `time`), evaluated when the effect runs:

```jsonc
{ "acquire": "lean-core-heap", "units": { "expr": "heapBase + event.inputBytes * inputNum / inputDen" },
  "then": "engine-heap-granted" }
```

- The value must be a whole number in `[1, 2^32)`; any other value fails the step with
  `Effect units of "<resource>" evaluated to <v>, not a whole number in [1, 2^32).` (`/` on integers is the
  expression language's division; write coefficients as a numerator and a denominator to keep them exact.)
- The static check that units can be granted (`Class "<c>" of "<r>" can never grant <n> units.`) applies to literal
  units only. A computed request larger than the class can ever grant is refused at run time like any other request
  that exceeds the class (`refused`, reason `never`).
- Computed units are in the behaviour calculus (`Core.Behav.Effect.request` and `.release` carry an optional units
  expression, evaluated by `unitsOfE` in the step, as `sizeOfE` evaluates a message size) and in the legacy
  interpreter, so a scenario that uses them is simulated, explored and refined on the same semantics as every other.
- The Rust oracle is frozen and does not read computed units; the goldens it no longer matches are listed in
  `tests/conformance/expected-differences.json`.

## 2. Probes

A `probe` (section `probes`) binds a modelled quantity to a reading of the running system:

```jsonc
{ "id": "lean-heap-peak", "name": "Lean core heap peak",
  "reads": "lean-heap-peak",                      // a reading of the probe registry (src/core/probes.js)
  "component": "lean-call-boundary",              // where the reading is taken
  "models": { "resource": "lean-core-heap", "reading": "max-held" },
  "unit": "B",
  "deterministic": true,                           // repeats of one input must give the same reading
  "comparison": { "tolerance": "0.05" } }          // or "exact"
```

| Field | Meaning |
|---|---|
| `reads` | A reading of the registry in `src/core/probes.js`: `lean-heap-peak` (the most bytes the Lean core's allocator has held from the system since the instance started, read from dlmalloc's `max_footprint` through `exegra_heap_peak` in `formal/wasm/glue.c`), `lean-heap-in-use` (bytes the allocator has handed out now), `lean-linear-memory` (the WebAssembly memory's size; it grows by emscripten's geometric steps and never shrinks), `js-heap-used` (V8 `heapUsed`), `process-rss` (resident set). Each states whether it is deterministic for a fixed build and input. |
| `models` | The modelled quantity: a resource and a reading of it, `held` (units held after the step) or `max-held` (the most units held at any point of the run so far). |
| `deterministic` | Declared by the specification and checked by `exegra measure`: a deterministic probe whose repeats differ is reported (`measure.nondeterministic`) and the run is not recorded. A probe the registry marks nondeterministic may not be declared deterministic (validation error `probe.deterministic`). |
| `comparison` | `exact`, or a relative `tolerance` (an exact decimal): a reading `m` agrees with a prediction `p` when `|m − p| ≤ tol · m`. |

Validation (`src/core/probes.js`, called by `validateModel`): `probe.reads-unknown`, `probe.resource-unknown`,
`probe.reading-unknown`, `probe.component-unknown`, `probe.deterministic`, `probe.comparison`.

**Recording.** `exegra measure --project <p> [--scenarios a,b] [--repeat N] --out <file.jsonl>` runs, for each
scenario of the project that the Lean engine can run, the engine call alone on a fresh instance of the Lean core
(`resetLean` in `src/core/lean.js`: the engine input is derived first, then the instance is dropped, so the reading
covers exactly one `engine.run` call and the runtime's initialisation), and writes rows of the recorded-trace format
(`src/core/recorded-trace.js`) with a `measures` member:

```jsonl
{"run":"exegra/visual-edit-flow","time":0,"event":"engine-call-started","payload":{"inputBytes":48211}}
{"run":"exegra/visual-edit-flow","time":1,"event":"engine-call-replied","payload":{"outputBytes":391022}}
{"run":"exegra/visual-edit-flow","time":2,"event":"engine-call-finished","measures":{"lean-heap-peak":8716288}}
```

The file starts with a header row `{"header": {...}}`: the tool and its version, the build of the Lean core
(`src/engine/lean/build-info.json`'s key), the Node version, the date, the repeat count and the projects measured. Appending (`--append`) to a file whose
header names another build or repeat count is refused (`measure.append`), so one file is always one build. A recorded run is
evidence: a fidelity claim names the file and its digest.

## 3. The `measure` divergence

`replayRecordedTrace` keeps, while it replays, the units each behaviour holds per resource (acquire adds the
evaluated units and release removes them; `use` counts towards `max-held` only; requests are assumed granted at once,
since a replay drives no contention, and the `then` and `refused` events of resource effects are not predicted).
A recording keys its `measures` by the registry's reading ids, never by probe ids: the specification binds a reading
to the model through a probe's `reads`, so the recording does not depend on what the specification calls its probes.
After a row with `measures`, every probe whose `reads` names one of them is compared with the replay's reading of
its `models` resource (`held` or `max-held`). A reading outside the probe's comparison is the divergence `measure`
(`probe`, `predicted`, `measured`, `tolerance`). A reading the registry does not know is `measure` too, with reason
`unknown-reading`; a registry reading no probe reads is an observation the specification predicts nothing about and
is not compared. A replay's result lists every comparison
(`measures`: row, probe, predicted, measured, agrees).

## 4. Fit and hold-out

The coefficients of a computed demand are behaviour variables (the language has no fractions in a variable's
initial value, so a coefficient is stored scaled: `perInput` with scale 1000 is read as `perInput / 1000` by the
behaviour's own expression). `exegra fit <claim> [--out ops.json]` reads the claim's recording, takes its fit runs,
and computes the parameters by weighted least squares over the rationals (normal equations solved with `BigInt`
fractions, weight `1/m^2`, so it minimises the squared relative error), each coefficient times its scale rounded to
an integer. It prints the coefficients and the `SetProperty` operations that set the variables; `--out` writes them
for `exegra apply --file`. It changes nothing itself, and it never reads a hold-out run. A parameter may list `also`
targets, further `{behavior, variable}` set to the same value: the same coefficient at another level of the model
(section 5), so the members of an abstraction carry exactly the abstraction's fitted coefficients.

The claim method `fidelity` (the self-specification's claim is `lean-core-heap-model-fits`):

```jsonc
"evaluate": { "method": "fidelity",
  "probe": "lean-heap-peak",
  "scenario": "lean-core-heap-sim",          // the scenario that runs the model for one recorded run
  "measurement": { "file": "evidence/memory/lean-heap.jsonl", "digest": "sha256:<hex>" },
  "inputs": { "engine-call-started": ["inputBytes"], "engine-call-replied": ["values", "stringBytes"] },
  "parameters": [
    { "behavior": "lean-core-heap-flow", "variable": "base", "feature": "1", "scale": 1 },
    { "behavior": "lean-core-heap-flow", "variable": "perInput", "feature": "inputBytes", "scale": 1000,
      "also": [{ "behavior": "lean-input-heap-flow", "variable": "perInput" }] }, ... ],
  "split": { "every": 2, "holdout": 1 },     // default; or "fit"/"holdout": [run ids], never overlapping;
                                             // or "holdoutMatching": [substrings]: a run whose id contains one is held out
  "minHoldout": 8,                           // default 8: the fewest judged hold-out runs that decide
  "criterion": { "on": "excess", "baseline": 1382496, "minExcess": 500000, "tolerance": "0.10" },
                                             // optional; without it, the probe's comparison on the whole reading
  "preregistration": { "form": "sha256:<hex>", "fitRuns": "sha256:<hex>", "holdoutRuns": "sha256:<hex>" } }
                                             // optional; exegra fit --preregister computes it
```

A feature is `1` (the constant term) or the name of an input field. The split holds out every `every`-th run from
offset `holdout`, in the order runs first appear in the recording. The split is fixed by the claim before the fit
runs, so changing it after seeing a result is visible in the specification's history.

For each hold-out run the scenario's payloads for the listed events are replaced by the run's recorded values, the
Lean engine runs the scenario, and the probe's modelled reading is taken from its measured outputs (`max-held` is
the utilisation metric's `maxHeld` of the resource, `held` the units held at the end of the run). The run agrees when
the reading lies within the probe's comparison of the measured value. The fit runs are judged the
same way against the model fitted on them: a fit run outside the comparison violates the claim too, because it shows
a demand the model's form does not have (a weighted fit absorbs such a run, and a hold-out verdict alone would never
show it). The result lists every hold-out run (`runs`) and every fit run (`fit`) with predicted, measured and
relative error, the largest error of each (`worst`, `fitWorst`), the range of each input over the fit runs, the
hold-out runs outside it (`extrapolated`, with how many of them would agree), how many runs were judged, how a
constant fitted on the fit runs does on the judged ones (`baselines`), whether the claim is pre-registered, and the
build the file measured.

**The criterion.** By default a run agrees when the probe's comparison holds of the whole reading, and every run inside
the fit range is judged. With `criterion: {on: "excess", baseline, minExcess, tolerance}` a run agrees when
`|m - p| <= tolerance * (m - baseline)`, in exact arithmetic, and only runs whose measured excess `m - baseline` is at
least `minExcess` are judged: near the baseline a constant agrees as well as any model, so such a run says nothing
about the model. Choose the baseline from the fit runs (the self-specification uses the smallest peak of any fit run)
and fix the criterion before the hold-out runs are measured.

**Pre-registration.** `exegra fit <claim> --preregister [--holdout-list <file>] --out ops.json` adds to the fit's
operations the claim's `preregistration`: the sha-256 digests of its model form (probe, scenario, inputs, parameters,
split, criterion, minimum hold-out, and the behaviours its parameters set, with the fitted values left out, so that
fitting changes no digest), of its fit run ids and, with `--holdout-list` (one run id per line), of the hold-out run
ids to be measured. Commit it before measuring the hold-out runs. A claim whose current form, fit runs or hold-out runs
differ from the registered ones is inconclusive: a verdict would judge a model or runs chosen after the registration.
Registering again needs `--replace`, and the history shows it. Without a pre-registration the result says so.

## 5. Quantity refinement

A declared abstraction may relate its resources to its members' resources:

```jsonc
"abstracts": { "members": ["lean-input-memory-flow", "lean-trace-memory-flow"],
               "quantities": [{ "resource": "lean-core-heap", "members": ["lean-heap-input", "lean-heap-trace"],
                                "relation": "bounds" }] }
```

`relation` is `equals` (the abstract reading equals the sum of the members' readings) or `bounds` (it is at least
that sum). The refinement check (`engine.refineBoundary`) then compares, at every pair of corresponding boundary steps
of the certificate (and at the initial configurations), the units the abstract run holds of `resource` (the sum of
the `units` of its `held` entries in the step's configuration) with the sum of the units the members' run holds of
the listed resources. The readings form two aligned lists, point 0 the initial configurations and point `k + 1` the
`k`-th pair of the correspondence, compared by `Quantity.qcheck`. A point that breaks the relation is a
counterexample with reason `quantity` (`resource`, `members`, `relation`, `abstractValue`, `memberSum`,
`memberValues`, `at` the point, `abstractIndex` and `concreteIndex` the steps of the pair, null at point 0). A
certificate lists each quantity as `{resource, members, relation, points, maxAbstract, maxMemberSum}`, and
`exegra refine` prints them per run as `quantityChecks`.

- **Validation** (`checkComposition`): `behavior.abstraction-quantity` when `quantities` is not a list, a resource
  is not a resource, the abstract resource is not used or acquired by a transition of the abstraction, a member
  resource is not used or acquired by any member, the member list is empty, a resource is repeated (a member
  resource listed twice, the abstract resource mapped twice or listed among its own members), or the relation is
  not `equals` or `bounds`. An id that names no entity at all is refused first by reference resolution
  (`ref.unresolved`).
- **Levels.** `exegra refine --finest` reads each quantity through the member abstractions' own quantities: a
  member resource that a member abstraction maps is replaced by its members, recursively, and the relation is
  `equals` only when every level is (`finestQuantities`, justified by `bounds_trans`, `equals_trans` and
  `equals_bounds`). A member resource that a member abstraction uses but does not map cannot be read at the finest
  level; that quantity is not checked and the result is `incomplete`.
- **Scope.** Quantities are compared on the scheduler's run of each driving scenario. The exploration
  (`refine --explore`, `engine.refineExplore`) compares boundary traces only and does not read quantities; the
  result's `scope` says so. A quantity whose resources an engine input lacks is not checked and is noted.

Proved in `formal/Exegra/Quantity.lean`, each pinned to the standard axioms:

| Theorem | Statement |
|---|---|
| `qcheck_none_iff` | The comparison is exact: `qcheck r as ms i = none` exactly when the abstract readings `as` and the member readings `ms` have the same length and every corresponding pair is related (`related r a m`: `a = Σ m` for `equals`, `Σ m ≤ a` for `bounds`). |
| `bounds_trans` | Level by level composes: for members `i` of a list, if at every position `p` the reading `a p` bounds the sum of the members' readings `m i p`, and each `m i p` bounds the sum of its own members' readings `fine i p`, then `a p` bounds the sum of `members.flatMap (fine · p)`, the readings of all the finest members. |
| `equals_trans` | The same for `equals`. |
| `equals_bounds` | `equals` implies `bounds`. |
| `sum_perm` | The sum of the members' readings does not depend on the order the members are listed in: a permutation (`List.Perm`) of the member resources gives the same sum (`related_perm` lifts it to the relation). |

Positions in `bounds_trans` and `equals_trans` are the corresponding points of the runs: those of the two
certificates composed, which `Agrees.trans` (`formal/Exegra/Boundary.lean`) makes a correspondence of the top and the
finest run. So refining a memory model further only needs each new level checked against its parent: the relation
to every level above follows.

**A known limit of the boundary comparison.** The grant (`then`) and refusal events of a resource effect carry the
resource's id in their payload, and an abstraction's own events are never hidden (`hiddenFor`), so an abstraction
that consumes its own grant event shows a boundary step no member step can match. The fixture
(`tests/fixtures/quantity-refinement/spec.jsonc`) names the members' internal grant event as the abstraction's
grant event without consuming it. Two abstractions stacked on each other cannot both do this, so a level-by-level
check of a stack of abstractions that each acquire a resource fails on the grant steps; `--finest` is not affected.
