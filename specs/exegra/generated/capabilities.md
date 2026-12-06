# Capability matrix

Generated from the specification by `exegra generate`; do not edit. A claim belongs to a class through its
`guaranteeClass`. It is listed as established only when Lean shows it established: proved, fresh, and with no
open assumption (formal/Exegra/Verdict.lean, `shownEstablished`). Every other claim of the class is listed with
its status.

| Class | Established | Not established |
|---|---|---|
| 1. Well-formedness | none | `probes-validated` (supported) |
| 2. Consistency | none | `computed-resource-units` (supported) |
| 3. Safety | none | none |
| 4. Liveness | none | none |
| 5. Compositionality | none | none |
| 6. Refinement | `quantity-bounds-compose`, `quantity-check-exact`, `quantity-equals-compose`, `quantity-equals-implies-bounds`, `quantity-sum-order-free` | `lean-core-heap-phases-refine` (verified) |
| 7. Implementation conformance | none | none |
| 8. Simulation fidelity | none | `draw-memory-independent-of-support` (supported), `fidelity-criterion-judges-discriminating-runs` (supported), `fidelity-extrapolation-undecided` (supported), `fidelity-fit-on-fit-runs` (supported), `fidelity-judged-on-holdout` (supported), `fidelity-preregistration-enforced` (supported), `lean-core-heap-model-fits` (inconclusive), `measure-records-fresh-engine-calls` (supported), `metrics-run-memory-independent-of-state-size` (supported), `quantity-refinement-checked` (supported), `replay-reports-measure-divergence` (supported) |
| Change impact | none | `admit-refuses-theorem-weakening` (supported), `admit-takes-change-sets` (supported), `change-impact-remarks-dependents` (supported), `impact-changed-claim-remarked` (proved), `impact-direct-dependency-remarked` (proved), `impact-proof-only-not-weakened` (proved), `impact-statement-change-weakens` (proved), `verify-reruns-only-impacted-evidence` (supported) |

## Counts

| What | Count |
|---|---|
| Components | 132 |
| Relationships | 393 |
| Behaviors | 45 |
| Scenarios | 39 |
| Claims | 667 |
| Claims shown established | 33 |
| Claims inconclusive | 58 |
| Claims not-evaluated | 45 |
| Claims proved | 189 |
| Claims supported | 350 |
| Claims verified | 23 |
| Claims violated | 2 |
