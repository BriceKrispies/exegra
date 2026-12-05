# Worked example: the Lean core's heap, simulated and measured

This is the first real use of the fidelity machinery of [fidelity.md](fidelity.md): exegra's own specification models
the heap its Lean core uses for one engine call, exegra measures the real heap over every scenario it has, and the
claim `lean-core-heap-model-fits` compares the two. The result is **violated**, and the reasons are the useful part.
An adversarial review (summarised below) attacked the result; the fixes it forced are in the code and the
specification, and what it found that is not fixed is listed as a limit.

Reproduce (Node 24, the Lean core built with `node tools/build-formal-wasm.js`):

```sh
node cli/exegra.js measure --project exegra --repeat 3 --out specs/exegra/evidence/memory/lean-heap.jsonl
for f in tests/fixtures/*/spec.jsonc; do node cli/exegra.js measure --spec $f --repeat 3 --out specs/exegra/evidence/memory/lean-heap.jsonl --append; done
node cli/exegra.js fit --project exegra lean-core-heap-model-fits --out ops.json     # then exegra apply --file ops.json
node cli/exegra.js evaluate --project exegra lean-core-heap-model-fits
node cli/exegra.js replay --project exegra lean-core-heap-flow --trace specs/exegra/evidence/memory/lean-heap.jsonl --untimed
node cli/exegra.js refine --project exegra lean-core-heap-flow
```

(The recording here skips the fidelity and quantity-refinement fixtures, which are about the method itself.)

## What is modelled

- **The model** (`lean-core-heap-flow`, subject `lean-call-boundary`): one call acquires
  `base + floor(inputBytes * perInput / 1000)` bytes of the resource `lean-core-heap` when the request arrives and
  `1 + floor(outputBytes * perOutput / 1000)` more when the reply is written, and releases both at the end. Units are
  computed from the event (section 1 of fidelity.md); the Lean engine runs it.
- **The probe** `lean-heap-peak` binds the resource's most-held to dlmalloc's `max_footprint` (`mallinfo().usmblks`,
  exported from `formal/wasm/glue.c`), read after one `engine.run` on a fresh instance, tolerance 0.05.
- **Two levels**: `lean-input-heap-flow` and `lean-reply-heap-flow` hold the two phases on their own resources; the
  abstraction declares `quantities: equals`, so at every step the whole equals the sum of the phases
  (`lean-core-heap-phases-refine`, checked in Lean, `Exegra.Quantity`).

## What was measured

76 runs: the 38 scenarios of exegra itself and 38 of the fixture specs that have scenarios (one more, in
`readiness-machines`, is refused by the lowering and skipped), each repeated 3 times on a fresh instance. The peak was
identical across repeats on every run, and an independent re-measurement in another order with 5 repeats gave the
same bytes. The runtime's initialisation alone peaks at 1,382,816 B, every time. Readings range from 1.38 MB to
137.7 MB; 50 of the 76 are below 2 MB. Build `2c356763e176…` (the link key of the Lean core).

## The fit

`exegra fit` on the 38 fit runs (every second run), weighted least squares minimising squared relative error:

| Coefficient | Value | Meaning |
|---|---|---|
| base | 1,358,518 B | the fixed footprint (just under the init peak: the model is additive, the real reading is closer to max(init, init in use + call)) |
| perInput | 17.312 B per request byte | |
| perOutput | 9.577 B per reply byte | of which about 2 B is the reply itself, still held after the call |

The members carry the same coefficients (`also` targets), and the refinement holds: at most 2,220,001 units held by
the abstraction and by the sum of the phases at every step.

## The result

**Violated.** Hold-out: 36 of 38 within 5% (median error 0.76%). Fit runs, judged against the model fitted on them:
35 of 38. The five runs outside are exactly the five whose own heap exceeds 5 MB:

| Run | Measured | Predicted | Error | Why |
|---|---|---|---|---|
| behaviour-order/big-draw (fit) | 41.4 MB | 1.39 MB | 96.6% | a delay drawn from a uniform distribution over a million values: the heap depends on what the input contains, not its size |
| liveness/zeno (hold-out) | 14.3 MB | 13.0 MB | 9.1% | long trace; the per-reply-byte cost here is about 10.5 B |
| liveness/blink-f4 (fit) | 11.5 MB | 10.6 MB | 7.7% | as zeno |
| contention/contention-per-entity (hold-out, extrapolated) | 137.7 MB | 147.3 MB | 7.0% | about 9.0 B per reply byte; outside the fit runs' reply range |
| contention/contention-shared (fit) | 75.6 MB | 80.5 MB | 6.4% | as above |

The review found that fitting on all 76 runs (no hold-out at all) still fails the same five, and that none of 2000
random 50/50 splits passes:
the model's form, not the split, is what fails. One linear cost per reply byte cannot serve both the liveness and the
contention traces, and nothing in the sizes sees a million-value distribution.

**Error on the excess.** Relative error on the total flatters the model, because the fixed 1.38 MB dominates most
readings: 10 hold-out runs that pass are passed as well by the constant 1,382,816. On the part above the init peak,
for the 54 runs whose excess is at least 100 KB, 21 are within 5%; the review measured a median excess error of 5.3%
on hold-out runs and 7.3% on fit runs (p90 10.7% and 17.1%). Against baselines on the same split (hold-out runs
within 5%): constant 3/38, init constant 10/38, base + request size 20/38, base + reply size 8/38, the full model 36/38.
The model is much better than any of them, but its strength comes from the reply size, which is known only after the
call.

**The replay.** `exegra replay` of the recording against the model gives 76 runs, 76 comparisons and 5 `measure`
divergences, the same five runs.

## Every run

Ordered by measured peak. "Error on excess" is |measured − predicted| over (measured − 1,382,816), shown where the
excess is at least 100 KB.

| Run | Role | Request B | Reply B | Predicted B | Measured B | Error | Error on excess | Within 5% |
|---|---|---|---|---|---|---|---|---|
| tests/fixtures/behaviour-order/divide | hold-out | 518 | 1445 | 1,381,324 | 1,382,816 | 0.11% | – | yes |
| tests/fixtures/identity/lend-one | hold-out | 633 | 1629 | 1,385,077 | 1,382,816 | 0.16% | – | yes |
| tests/fixtures/scenario-input/move-begins | fit | 550 | 1494 | 1,382,348 | 1,382,816 | 0.03% | – | yes |
| tests/fixtures/behaviour-order/sampled | hold-out | 727 | 1515 | 1,385,613 | 1,386,912 | 0.09% | – | yes |
| tests/fixtures/behaviour-order/order-ba | hold-out | 772 | 1629 | 1,387,483 | 1,391,008 | 0.25% | – | yes |
| tests/fixtures/behaviour-order/order-ab | fit | 772 | 1629 | 1,387,483 | 1,391,008 | 0.25% | – | yes |
| tests/fixtures/within/lost | hold-out | 993 | 2328 | 1,398,004 | 1,395,104 | 0.21% | – | yes |
| tests/fixtures/machine-coverage/short-code | fit | 1341 | 1406 | 1,395,199 | 1,395,104 | 0.01% | – | yes |
| tests/fixtures/premises/rejected | fit | 1188 | 1576 | 1,394,178 | 1,395,104 | 0.07% | – | yes |
| tests/fixtures/readiness-time/run | hold-out | 1434 | 2542 | 1,407,688 | 1,407,392 | 0.02% | – | yes |
| tests/fixtures/within/happy | hold-out | 961 | 3387 | 1,407,592 | 1,407,392 | 0.01% | – | yes |
| tests/fixtures/composition/race-ba | hold-out | 828 | 3830 | 1,409,532 | 1,415,584 | 0.43% | – | yes |
| tests/fixtures/composition/race-ab | fit | 828 | 3831 | 1,409,542 | 1,415,584 | 0.43% | – | yes |
| tests/fixtures/within/slow | fit | 1043 | 4514 | 1,419,805 | 1,419,680 | 0.01% | – | yes |
| tests/fixtures/composition/writer-front-only | hold-out | 1628 | 4057 | 1,425,555 | 1,427,872 | 0.16% | – | yes |
| tests/fixtures/composition/writer-at-top | fit | 1540 | 4343 | 1,426,771 | 1,427,872 | 0.08% | – | yes |
| tests/fixtures/composition/writer-front-assumed | fit | 1631 | 4060 | 1,425,636 | 1,427,872 | 0.16% | – | yes |
| tests/fixtures/composition/writer-stale-at-store | hold-out | 1728 | 4228 | 1,428,925 | 1,431,968 | 0.21% | – | yes |
| tests/fixtures/composition/writer-at-store | fit | 1722 | 4262 | 1,429,147 | 1,431,968 | 0.20% | – | yes |
| tests/fixtures/multiplayer/command-unauthenticated | fit | 3631 | 6061 | 1,479,424 | 1,468,832 | 0.72% | – | yes |
| tests/fixtures/composition/writer-at-members | hold-out | 2150 | 7451 | 1,467,097 | 1,472,928 | 0.40% | – | yes |
| exegra/two-session-edit-race | hold-out | 5798 | 3337 | 1,490,851 | 1,477,024 | 0.94% | – | yes |
| tests/fixtures/replay-timing/timed-wait-run | fit | 2690 | 7635 | 1,478,208 | 1,485,216 | 0.47% | 6.8% | yes |
| tests/fixtures/multiplayer/command-commit-lost | fit | 3712 | 10809 | 1,526,298 | 1,517,984 | 0.55% | 6.2% | yes |
| exegra/engine-conformance-agrees | fit | 6942 | 8670 | 1,561,730 | 1,546,656 | 0.97% | 9.2% | yes |
| tests/fixtures/multiplayer/command-happy-path | hold-out | 3624 | 14636 | 1,561,425 | 1,550,752 | 0.69% | 6.4% | yes |
| exegra/lean-core-heap-sim | fit | 6630 | 9374 | 1,563,071 | 1,550,752 | 0.79% | 7.3% | yes |
| tests/fixtures/multiplayer/command-ack-before-durable | hold-out | 3720 | 14935 | 1,565,951 | 1,554,848 | 0.71% | 6.5% | yes |
| tests/fixtures/race/lost-update-race | hold-out | 2466 | 15489 | 1,549,548 | 1,558,944 | 0.60% | 5.3% | yes |
| tests/fixtures/race/atomic-increments | fit | 2574 | 15272 | 1,549,339 | 1,558,944 | 0.62% | 5.5% | yes |
| tests/fixtures/multiplayer/command-slow-commit | hold-out | 3714 | 15885 | 1,574,945 | 1,563,040 | 0.76% | 6.6% | yes |
| tests/fixtures/runtime-faults/run | hold-out | 1991 | 15969 | 1,545,922 | 1,563,040 | 1.10% | 9.5% | yes |
| exegra/lean-core-heap-phases-sim | hold-out | 7137 | 10558 | 1,583,187 | 1,571,232 | 0.76% | 6.3% | yes |
| exegra/engine-conformance-diverges | hold-out | 6992 | 12215 | 1,596,547 | 1,579,424 | 1.08% | 8.7% | yes |
| tests/fixtures/behaviour-order/blink | fit | 657 | 19958 | 1,561,029 | 1,579,424 | 1.16% | 9.4% | yes |
| exegra/prove-accepted | fit | 7148 | 13205 | 1,608,729 | 1,591,712 | 1.07% | 8.1% | yes |
| exegra/prove-lean-rejects | hold-out | 7203 | 14401 | 1,621,135 | 1,604,000 | 1.07% | 7.7% | yes |
| exegra/markdown-import-coverage-fails | hold-out | 11859 | 6777 | 1,628,725 | 1,604,000 | 1.54% | 11.2% | yes |
| tests/fixtures/liveness/eight-clients | fit | 2451 | 17394 | 1,567,532 | 1,608,096 | 2.52% | 18.0% | yes |
| exegra/markdown-import | fit | 11787 | 9080 | 1,649,534 | 1,624,480 | 1.54% | 10.4% | yes |
| exegra/preferences-remembered | hold-out | 7468 | 17995 | 1,660,143 | 1,632,672 | 1.68% | 11.0% | yes |
| exegra/write-with-stale-base-hash | fit | 13268 | 14568 | 1,727,731 | 1,698,208 | 1.74% | 9.4% | yes |
| exegra/camera-remembered | fit | 11524 | 22758 | 1,775,975 | 1,718,688 | 3.33% | 17.1% | yes |
| exegra/simulation-reload-cancels-run | fit | 11045 | 23108 | 1,771,035 | 1,767,840 | 0.18% | 0.8% | yes |
| exegra/cli-trace-refused | hold-out | 17727 | 15263 | 1,811,581 | 1,796,512 | 0.84% | 3.6% | yes |
| exegra/cli-trace-written | fit | 17678 | 15612 | 1,814,076 | 1,812,896 | 0.07% | 0.3% | yes |
| exegra/cli-apply | hold-out | 16678 | 20810 | 1,846,545 | 1,837,472 | 0.49% | 2.0% | yes |
| exegra/cli-apply-partial-write | fit | 16774 | 23103 | 1,870,167 | 1,857,952 | 0.66% | 2.6% | yes |
| exegra/real-write-recorded | fit | 21078 | 20855 | 1,923,149 | 1,898,912 | 1.28% | 4.7% | yes |
| exegra/production-read-only-edit | fit | 25287 | 21390 | 2,001,139 | 1,943,968 | 2.94% | 10.2% | yes |
| exegra/simulation-panel-run | hold-out | 11739 | 42894 | 1,972,539 | 1,976,736 | 0.21% | 0.7% | yes |
| tests/fixtures/deep-states/twr-stale-writer-log-late | fit | 11507 | 57269 | 2,106,193 | 2,148,768 | 1.98% | 5.6% | yes |
| exegra/rejected-edit | fit | 33508 | 45759 | 2,376,842 | 2,300,320 | 3.33% | 8.3% | yes |
| exegra/import-unparseable-bundle | fit | 41002 | 39558 | 2,447,191 | 2,374,048 | 3.08% | 7.4% | yes |
| tests/fixtures/liveness/count-to-100 | hold-out | 715 | 102822 | 2,355,623 | 2,472,352 | 4.72% | 10.7% | yes |
| exegra/edit-with-disk-conflict | hold-out | 33541 | 73958 | 2,647,475 | 2,607,520 | 1.53% | 3.3% | yes |
| exegra/live-session | fit | 62406 | 7066 | 2,506,562 | 2,619,808 | 4.32% | 9.2% | yes |
| exegra/layout-move-saved | fit | 38681 | 57207 | 2,576,035 | 2,652,576 | 2.89% | 6.0% | yes |
| exegra/source-edit-flow | hold-out | 33417 | 77753 | 2,681,674 | 2,664,864 | 0.63% | 1.3% | yes |
| exegra/visual-edit-flow | fit | 33409 | 77878 | 2,682,732 | 2,668,960 | 0.52% | 1.1% | yes |
| exegra/external-change-adopted | hold-out | 39269 | 72166 | 2,729,476 | 2,763,168 | 1.22% | 2.4% | yes |
| exegra/own-write-notice-ignored | fit | 39264 | 70718 | 2,715,523 | 2,779,552 | 2.30% | 4.6% | yes |
| exegra/undo-restores-and-saves | hold-out | 38748 | 83660 | 2,830,535 | 2,890,144 | 2.06% | 4.0% | yes |
| exegra/generate-from-panel | hold-out | 39885 | 85194 | 2,864,910 | 2,890,144 | 0.87% | 1.7% | yes |
| exegra/commit-reevaluates-claims | hold-out | 40426 | 88466 | 2,905,611 | 2,918,816 | 0.45% | 0.9% | yes |
| exegra/conflict-resolved-by-reload | hold-out | 39420 | 87783 | 2,881,655 | 2,935,200 | 1.82% | 3.4% | yes |
| exegra/export-after-save | fit | 41014 | 87845 | 2,909,844 | 2,963,872 | 1.82% | 3.4% | yes |
| exegra/app-start-and-open | hold-out | 42975 | 91930 | 2,982,915 | 3,000,736 | 0.59% | 1.1% | yes |
| exegra/conflict-resolved-by-overwrite | fit | 39426 | 111644 | 3,110,275 | 3,140,000 | 0.95% | 1.7% | yes |
| exegra/import-bundle | hold-out | 41549 | 133727 | 3,358,518 | 3,279,264 | 2.42% | 4.2% | yes |
| exegra/cli-verify-with-open-session | hold-out | 43553 | 137192 | 3,426,395 | 3,381,664 | 1.32% | 2.2% | yes |
| tests/fixtures/liveness/blink-f4 | fit | 748 | 961913 | 10,583,708 | 11,467,168 | 7.70% | 8.8% | **no** |
| tests/fixtures/liveness/zeno | hold-out | 933 | 1216734 | 13,027,332 | 14,330,272 | 9.09% | 10.1% | **no** |
| tests/fixtures/behaviour-order/big-draw | fit | 705 | 2375 | 1,393,468 | 41,376,160 | 96.63% | 100.0% | **no** |
| tests/fixtures/contention/contention-shared | fit | 41369 | 8187904 | 80,490,255 | 75,635,104 | 6.42% | 6.5% | **no** |
| tests/fixtures/contention/contention-per-entity | hold-out | 41555 | 15168788 | 147,349,401 | 137,726,368 | 6.99% | 7.1% | **no** |

## The adversarial review

An independent agent was asked to break the result. What it found, and what was done:

| Finding | Severity | Outcome |
|---|---|---|
| Evaluation never checked that the coefficients were the fit: hand-tuned coefficients (chosen with the hold-out runs in view) turned the claim *supported*, and the result said "fitted" | fatal | **Fixed.** The evaluation refits and is inconclusive unless every listed variable (and its `also` targets) equals the fit; tested, off-by-one included |
| Headline accuracy mostly measures the init footprint | fatal to the wording | **Reported** here (error on the excess, baselines); fidelity.md states it as a limit |
| The model fails by its form; no split passes | fatal to the claim | **Accepted.** The claim stays violated; `verify` and CI list it as an expected violation |
| `outputBytes` is ex post: description, not prediction | serious | **Reported**; an ex-ante model needs input features (steps, exploration bounds, distribution supports) the recording does not yet carry |
| Only `engine.run` on a fresh instance; a long-lived instance peaks 48% higher after 38 calls; RSS ~650 MB vs a modelled 1.4–3 MB | serious | **Recorded** as unknowns of `lean-call-boundary` |
| The refinement was checked at sizes where the floors are inert; a reply phase rounding up passed | serious | **Fixed.** A second scenario with sizes that leave remainders; the round-up defect is now a counterexample |
| The claim's `strength` text says "this build does not evaluate refines-composition" while the status reads verified | serious | **Pre-existing** (src/core/claim-strength.js has no case for the method); reported, not fixed here |
| The build tie is a gitignored field hashing object names and sizes, never checked against the loaded module; the recording is not re-measured on evaluation | serious | **Recorded** as an unknown and in fidelity.md; not fixed |
| CI would see the violated claim as unexpected | serious | **Fixed**: `lean-core-heap-model-fits` is in CI's and `npm run verify`'s expected violations |
| Split leakage between near-twin scenarios | minor | small effect with 3 parameters (fixtures→exegra 36/38, exegra→fixtures 34/38); reported |
| Corpus wording ("the benchmark spec"), unverifiable "fixed before the fit", a doc example at 0.1 | minor | **Fixed** in the rationale and the doc |
| Fit runs without a reading are dropped silently; `extrapolated` does not affect the verdict | minor | reported |
| Determinism, request bytes, the exact tolerance arithmetic, digest pinning, replay ≡ evaluate | held | |

## What it means

The simulator does not yet predict exegra's memory use. It reproduces, after the fact, the allocator footprint of a
single fresh-instance engine call within 5% on 71 of 76 runs, mostly because a fixed footprint dominates, and it
misses every run whose own heap is large. What the work shows is that the loop is real and honest: the specification
carries a memory model that the Lean engine runs, the running system is measured deterministically, the comparison is
mechanical and pinned to a build and a digest, and the result — including an adversary's tuning attack — cannot be
talked into "supported". The next refinement of the model needs input features beyond sizes (distribution support,
trace length per kind), and a recording of the other engine functions and of long-lived instances.
