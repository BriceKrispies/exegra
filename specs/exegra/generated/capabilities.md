# Capability matrix

Generated from the specification by `exegra generate`; do not edit. A claim belongs to a class through its
`guaranteeClass`. It is listed as established only when Lean shows it established: proved, fresh, and with no
open assumption (formal/Exegra/Verdict.lean, `shownEstablished`). Every other claim of the class is listed with
its status.

| Class | Established | Not established |
|---|---|---|
| 1. Well-formedness | none | `probes-validated` (not-evaluated) |
| 2. Consistency | none | `computed-resource-units` (not-evaluated) |
| 3. Safety | none | none |
| 4. Liveness | none | none |
| 5. Compositionality | none | none |
| 6. Refinement | `quantity-bounds-compose`, `quantity-check-exact`, `quantity-equals-compose`, `quantity-equals-implies-bounds`, `quantity-sum-order-free` | `lean-core-heap-phases-refine` (verified) |
| 7. Implementation conformance | none | none |
| 8. Simulation fidelity | none | `draw-memory-independent-of-support` (not-evaluated), `fidelity-criterion-judges-discriminating-runs` (not-evaluated), `fidelity-extrapolation-undecided` (not-evaluated), `fidelity-fit-on-fit-runs` (not-evaluated), `fidelity-judged-on-holdout` (not-evaluated), `fidelity-preregistration-enforced` (not-evaluated), `lean-core-heap-model-fits` (inconclusive), `measure-records-fresh-engine-calls` (not-evaluated), `metrics-run-memory-independent-of-state-size` (not-evaluated), `quantity-refinement-checked` (not-evaluated), `replay-reports-measure-divergence` (not-evaluated) |
| Change impact | none | `admit-refuses-theorem-weakening` (not-evaluated), `admit-takes-change-sets` (not-evaluated), `change-impact-remarks-dependents` (not-evaluated), `impact-changed-claim-remarked` (proved), `impact-direct-dependency-remarked` (proved), `impact-proof-only-not-weakened` (proved), `impact-statement-change-weakens` (proved), `verify-reruns-only-impacted-evidence` (not-evaluated) |

## Counts

| What | Count |
|---|---|
| Components | 132 |
| Relationships | 393 |
| Behaviors | 45 |
| Scenarios | 39 |
| Claims | 667 |
| Claims shown established | 33 |
| Claims inconclusive | 56 |
| Claims not-evaluated | 397 |
| Claims proved | 189 |
| Claims verified | 23 |
| Claims violated | 2 |
