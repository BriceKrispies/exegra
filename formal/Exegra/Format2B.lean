import Exegra.V2.B.Run
import Exegra.V2.Dispatch

/-
Format 2 on the proved scheduler (docs/assessment/2026-11-26/plan-M2.md, increment M2.5; the task's
criteria 14 and 15).

`V2.runInput` dispatches every decoded version-2 input:

* an input `Elab.elab` accepts runs `traceOfB`: the fold of the calculus scheduler `Exec.step`
  (`Core/BehavExec.lean`, proved a scheduler of `Sys.lts`), encoded as a format-2 trace;
* an input outside the fragment (`outOfFragment`) runs the legacy interpreter `traceOf`, and its
  trace says `"semantics": "legacy"`;
* an ill-typed input, or one with a number that is not an integer, is refused with the refusal's
  message.

**What is proved and what is encoding.** The states of a `traceOfB` run are the states `Exec.step`
computes (`runB_reach`: all reachable in the calculus), and the run ends as `runB_terminates` says.
Everything else in the trace is bookkeeping that no theorem is about, kept beside the calculus
state as format 2 keeps it: sequence numbers, sources, senders and targets as addresses, timer ids,
`scheduledAt`, delayed copies' `copyOf`, the streams' draw counts, the routes an entry carries
by behaviour id and instance, format 2's round-robin counters (the calculus keeps them modulo the
instance count), the creation order of keyed instances, the records of a step (fired
transitions with the values each `set` replaced, emitted entries, ignored behaviours with the
transitions they considered, fault records, draws, responsibility). The records are computed by
`stepRec`, which repeats the step with the calculus's own functions (winners, guard and effect
evaluation, the commit) and records as it goes; every committed step checks that the configuration
`stepRec` arrives at is the one `Exec.step` committed, and fails the run with an internal error
otherwise. The text of an error is format 2's: the failing guard or effect is the one the calculus
fails on, and its message is what the format-2 expression evaluator reports for that expression,
evaluated against the calculus configuration (encoding only: whether the step fails is decided by
the calculus).

Split under `V2/`: `B/Info` (bookkeeping, `Info`, messages), `B/Settle`, `B/Step` (`stepRec`),
`B/Run` (`loopB`), and `Dispatch` (`traceOfB`, `runInput`, `runAny`).
-/
