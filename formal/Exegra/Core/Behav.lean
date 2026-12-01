import Exegra.Core.Behav.Syntax
import Exegra.Core.Behav.Eval
import Exegra.Core.Behav.System
import Exegra.Core.Behav.Step
import Exegra.Core.Behav.Settle
import Exegra.Core.Behav.Links
import Exegra.Core.Behav.Routes
import Exegra.Core.Behav.Rel
import Exegra.Core.Behav.Facts
import Exegra.Core.Behav.OrderIndep
import Exegra.Core.Behav.PendingPerm
import Exegra.Core.Behav.SettleFacts
import Exegra.Core.Behav.Shape
import Exegra.Core.Behav.SortSound
import Exegra.Core.Behav.Time
import Exegra.Core.Behav.WF

/-
The instantaneous behaviour calculus (docs/foundations.md, M2; docs/assessment/2026-11-26/plan-M2.md,
increments M2.1 and M2.2).

Exegra's behaviours (machines with control states and typed variables, reacting to events by
guarded transitions whose effects set the machine's own variables and emit events) as a typed
calculus whose semantics is an `LTS` of `Exegra.Core.LTS`. It keeps the choices of
`Exegra.Core.Calculus` and adds sorts, events, payloads and errors:

* **Values** are integers, exact rationals (WG-5683: an untyped number that is not an integer is
  `Val.rat`), Booleans or strings; arithmetic is exact. No error is turned into a default value.
* **Arithmetic as format 2 computes it** (formal/Exegra/Expr.lean). Every arithmetic node (`+`, `-`,
  `*`, `/`, `%` and unary `-`) carries its arithmetic sort `ATy`: the declared integer type format 2's
  `staticTy` gives the node (Expr.lean:267-277: the type of its first operand that has one), or
  `untyped`. On a typed node both operands and the exact result must lie in the type's range, as
  format 2's `intResult` checks on every operator (Expr.lean:289-297; unary minus checks `x`, `0` and
  `-x`, Expr.lean:324): an operand out of range is the error `operand`, a result out of range
  `overflow`. `%` is the truncated remainder `Int.tmod` (sign of the dividend), format 2's `Num.fmod`
  (Number.lean:67-69, Expr.lean:364), and typed `/` is the truncated quotient `Int.tdiv`, format 2's
  `divIn` (Expr.lean:299-304, 363); a zero divisor is `divZero`, before any range check, as in format
  2. Untyped arithmetic is exact rational arithmetic, checked in the range `±(2^53 - 1)` (`Ty.num`),
  operands and result: an untyped `/` with a remainder gives the exact fraction (`ratChecked`), and an
  untyped operator with a non-integer operand computes on rationals (`arithVals`, `ratApply`); a typed
  operator with a non-integer operand is the error `operand`.
* **Scoped references.** A machine's expressions are `Expr S me`: its own variables are
  `Fin (S.vars me).length`, other machines `Fin S.machines`, so a reference to a variable or machine
  that does not exist cannot be written. A state of the wrong shape (a variable list shorter than
  the signature says) is not excluded by typing; reading or writing past its end is the error
  `shape`, never `0` and never a no-op. From a configuration of the right shape (`Cfg.Shaped`) no
  step fails with `shape` and every step keeps the shape (`shaped_invariant`, `deliver_ne_shape`).
* **Snapshot reads.** During the step that delivers an entry, every guard reads the configuration
  at the start of the step, and every effect reads other machines, their control states, the
  aggregates over instances and the time from that snapshot; only the machine's own variables are
  read as its earlier effects in the same transition left them. Writes are confined to the winner's
  own machine.
* **Counted instances, targets and replies** (M2.7). A machine is one instance: the instances of a
  counted behaviour are distinct machines with the same transitions, which `Exegra.Elab` lays out.
  `Ref.count g s` is the number of machines of `g` in the control state named `s`, `Ref.agg op g`
  the `sum`, `min` or `max` of one integer variable over `g`, both read from the snapshot; a sum,
  minimum or maximum outside `±(2^53 - 1)` is `overflow`, and the minimum or maximum of no instance
  is not typed (format 2 gives `null`). An entry a transition emits carries its sender; a `reply`
  effect addresses the sender of the delivered entry, and replying to an entry without a sender is
  the error `noRequester` (Format2.lean:1444-1448). A targeted entry is delivered only to its
  target (`target_only`).
* **The queue.** Phase 2 returns, per winner, the entries it emitted and the timers it set or
  cancelled, as one block tagged with its machine. The step removes the pending entries of those
  timers and puts the emitted entries into the pending list in machine-index order (whatever the
  order the winners fired in), each inserted before the first entry of a later time: on a sorted
  queue the position format 2's `insertE` gives (Format2.lean:1022-1025). Format 2 fires winners in
  listing order, which is machine-index order here.
* **Timers** (M2.2). `timer n after event` drops the machine's pending entry of timer `n`, if any,
  and queues `event` addressed to the machine; `cancel n` drops it (Format2.lean:1527-1547). The
  delay is fixed or computed (`Delay.expr`): an expression of a whole number evaluated when the
  timer is set, any other value the error `delay` (EX-4). Entries
  carry an optional target machine, and only the target takes part in the step that delivers them.
* **Faults** (M2.2), all-or-nothing per fault as in format 2: a fault mask is chosen in the initial
  state and kept (`mask_const`); format 2's run is the all-true mask over the scenario's faults.
  `drop`/`lose` drop the attempt of the event they act on; `delay`/`retry` re-queue it `by` later,
  once per fault and entry; `duplicate` queues a copy after a committed delivery, once per fault and
  entry; `enable`/`disable` make a `faultOnly` transition a candidate or skip an enabled one;
  `inject` adds an entry to the initial queue. Occurrences count attempts per event (`Cfg.attempts`),
  up to the cap `Cfg.attCap` past which no fault tells them apart (WG-5682: without it every step
  grows a count, no run returns to a state and every infinite run has infinitely many states);
  windows restrict a fault to entries delivered in them (Format2.lean:2098-2140, 2259-2305,
  1235-1258, 2374-2376).
* **Crash and pause** (EX-3). A machine state carries its incarnation and whether it is up; an
  entry the incarnation of the target it was made for and of its sender. A `crash` fault's edge stops
  its machines (`IOp.crash`: down, incarnation raised, timers removed, restart queued) and a restart
  entry brings one back in its initial state (`IOp.restart`); an acting `pause` keeps its machine out
  of every step and queues the parts of entries that would reach it at the window's end
  (`pauseCopies`). A machine that is down, paused or of another incarnation than the entry's takes no
  part in a step (`reachAt`).
* **Time.** Scheduling an entry at `2^53` or later is the error `timeBound`, as format 2's "Value time
  exceeds 2^53"; no entry is delivered after `stopAt`.
* **Errors are states.** A delivery that fails leads to the explicit state `.err mask c` (the
  configuration before the step), which has no successor (`err_deadlocked`). A safety property is
  stated so that `.err` violates it, so a failing run is a counterexample, never silently absent
  (review-M1, finding 6).
* **Labels.** A step is labelled by the delivered entry itself (not its position, so a label does
  not change when other entries are inserted or removed) and by its draws, one per sampled delay
  (`Sys.samples`, `Dist`), each in the support of its distribution. Any entry of minimal time not
  after `stopAt` may be delivered. `Step` is the declarative relation; `deliver` is the executable
  delivery of a label and `deliver_iff_step` proves it equal to `Step`; `pending_perm_bisim`: the
  pending list is a multiset.
* **Well-formedness** (`Sys.WF`, decidable: `Sys.wf`): the initial configuration has the shape of the
  signature, starts at time 0 with a sorted queue of entries below `2^53`, injected entries are below
  `2^53`, guards are Boolean and every effect is well-typed.

What is proved here:

* `lts_nonVacuous`, `err_deadlocked`, `mask_const`, `deliver_none_of_length_le`,
  `deadlocked_of_pending_nil`;
* `phase2_perm`, `phase2_perm_emitted`, `winners_nodup`, `deliver_perm`: **the whole delivery does
  not depend on the order of the winners** under every fault mask: firing the winners a step computes
  in any order gives the same successor state (time, machines, pending list and attempts all equal,
  or the error state in both); which error is reported may depend on the order;
* `shaped_invariant`, `deliver_ne_shape`, `shape_unreachable`: from a shaped initial configuration
  every reachable state is shaped, and no step from a reachable configuration fails with `shape`;
* `time_invariant`: times stay in order (no pending entry before the current time) and below `2^53`;
  `sorted_invariant`: the queue stays sorted by time;
* `Expr.eval_fits` (the static sort is sound for evaluation), `Expr.eval_ne_sort`, `deliver_ne_sort`,
  `sort_unreachable`: **no step of a well-formed system fails with `sort`**, from any reachable state;
* the forms of a step, `deliver_ok_form` and `deliver_error_form`, on which the invariants rest.

`Exegra.Core.BehavExec` adds the executable scheduler and the complete successor function with
`successors_complete` (M2.3); `Exegra.Core.BehavExecSound` proves the scheduler sound (`step_sound`).

The calculus is split under `Core/Behav/`. Definitions: `Syntax` (sorts, values, arithmetic, the
world of resources, signatures, expressions, configurations, static typing), `Eval`, `System`
(effects, transitions, faults, systems), `Step` (one step), `Settle` (settling the world), `Links`,
`Routes`, `Rel` (labels, `Step`, `Sys.lts`, the decidable `Sys.wf`). Proofs: `Facts`, `OrderIndep`,
`PendingPerm`, `SettleFacts` (settling and the forms of a delivery), `Shape`, `SortSound`, `Time`
(times and sorted queues), `WF`. The executable modules import the definitions and `Facts` only.

What is not here: workloads (after M2). No theorem here is about the format-2 interpreter
(`Exegra.V2`), which computes with exact rationals; `Exegra.Elab` (M2.4) maps format-2 input into
the calculus.
-/
