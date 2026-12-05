# Capability matrix

Generated from the specification by `exegra generate`; do not edit. A claim belongs to a class through its
`guaranteeClass`. It is listed as established only when Lean shows it established: proved, fresh, and with no
open assumption (formal/Exegra/Verdict.lean, `shownEstablished`). Every other claim of the class is listed with
its status.

| Class | Established | Not established |
|---|---|---|
| 1. Well-formedness | none | `probes-validated` (inconclusive) |
| 2. Consistency | none | `computed-resource-units` (inconclusive) |
| 3. Safety | none | none |
| 4. Liveness | none | none |
| 5. Compositionality | none | none |
| 6. Refinement | none | `lean-core-heap-phases-refine` (verified), `quantity-bounds-compose` (not-evaluated), `quantity-check-exact` (not-evaluated), `quantity-equals-compose` (not-evaluated), `quantity-equals-implies-bounds` (not-evaluated), `quantity-sum-order-free` (not-evaluated) |
| 7. Implementation conformance | none | none |
| 8. Simulation fidelity | none | `fidelity-fit-on-fit-runs` (inconclusive), `fidelity-judged-on-holdout` (inconclusive), `lean-core-heap-model-fits` (violated), `measure-records-fresh-engine-calls` (inconclusive), `quantity-refinement-checked` (inconclusive), `replay-reports-measure-divergence` (inconclusive) |
| Change impact | none | `admit-refuses-theorem-weakening` (not-evaluated), `admit-takes-change-sets` (not-evaluated), `change-impact-remarks-dependents` (not-evaluated), `impact-changed-claim-remarked` (not-evaluated), `impact-direct-dependency-remarked` (not-evaluated), `impact-proof-only-not-weakened` (not-evaluated), `impact-statement-change-weakens` (not-evaluated), `verify-reruns-only-impacted-evidence` (not-evaluated) |

## Counts

| What | Count |
|---|---|
| Components | 132 |
| Relationships | 393 |
| Behaviors | 45 |
| Scenarios | 39 |
| Claims | 656 |
| Claims shown established | 0 |
| Claims inconclusive | 161 |
| Claims not-evaluated | 470 |
| Claims verified | 23 |
| Claims violated | 2 |
