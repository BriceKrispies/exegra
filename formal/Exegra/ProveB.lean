import Exegra.ProveB.Core
import Exegra.ProveB.Json

/-
`exegra prove` on the behaviour calculus (plan-M2, M2.6; the task's criteria 18, 24 and 25).

The explore and temporal protocols (`exegra-lean explore`, `exegra-lean temporal`, `engine.explore`,
`engine.temporal`) read a version-2 engine input, elaborate it (`Elab.elabProve`, instance faults included) and search the
calculus's transition system `Sys.lts` through its complete and sound enumeration `Exec.gen`:

* **What is varied**: the delivery order among the entries of minimal time, the fault mask (every
  subset of the scenario's faults, chosen once per run) and the outcome of every draw, up to a cap
  on the size of a support (`drawCap`). A system with a support above the cap is reported
  `incomplete`, never `holds`.
* **What is counted**: the states the search visits are calculus states, which hold no sequence
  numbers, identities or stream counters.
* An input the elaborator refuses is not explored: one outside the fragment is reported `not
  covered by the calculus`, an ill-typed or non-integer one with the refusal's message.

**State invariants** (`claimInvB`): a claim expression over `time`, `<behavior>.state` and
`<behavior>.<variable>` (a behaviour with one instance) and the aggregates over instances
(`ClaimAgg.aggregate`), evaluated as `checkTrace` evaluates it on
a configuration. `exploreB sys P` searches for `s.ok ∧ P s`: `explore_holds_invariant` makes a
`holds` (returned only on an empty frontier) an invariant of `Sys.lts` with no bound,
`explore_cex_real` makes a counterexample a real run, replayed through the successor function to a
state where the property fails (an error state violates every invariant).

**Temporal claims** (`tcheckB`): `never m`, `precedes a b` and `eventually occurs expr`, with
matchers `event e` (a step that delivers `e`: neither dropped nor delayed, committed or failed) and
`transition t` (a committed step in which `t` fires). The search runs over pairs of a calculus
state and a monitor; `holds` is returned only on an empty frontier, and a run cut off by the bound
leaves the frontier non-empty, so it is `incomplete`, never judged on its last state.

Split into `ProveB/Core.lean` (the explorer and the verdicts) and `ProveB/Json.lean` (the
protocols); what the verdicts mean (`tcheckB_holds`, `tcheckB_cex`, `verdictOf_holds`) is in
`ProveBSound.lean`.
-/
