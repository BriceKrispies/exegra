import Exegra.Core.LTS
import Exegra.Resource
import Exegra.Number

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

`Exegra.Core.BehavExec` adds the executable scheduler with `step_sound` and the complete successor
function with `successors_complete` (M2.3).

What is not here: resources, links, workloads, keyed instances and routes (after M2). No theorem here is about the format-2
interpreter (`Exegra.V2`), which computes with exact rationals; `Exegra.Elab` (M2.4) maps format-2
input into the calculus.
-/

namespace Exegra.Core.Behav

/-! ### Sorts and values -/

/-- The largest magnitude of an integer without a declared range (`2^53 - 1`). -/
def maxSafe : Int := 9007199254740991

/-- Sorts. An integer sort carries its range. -/
inductive Ty where
  | int (lo hi : Int)
  | bool
  | str
  /-- JSON constants without expressions (objects, arrays, `null`): payload and `set` literals. -/
  | lit
  /-- Untyped numbers: exact rationals of magnitude at most `2^53 - 1` (WG-5683), an integer held
  as `Val.int`, any other as `Val.rat`. -/
  | num
  deriving DecidableEq, Repr

inductive Val where
  | int (v : Int)
  | bool (b : Bool)
  | str (s : String)
  /-- A JSON constant (object, array or `null`): its canonical text (object keys sorted), so that
  structurally equal constants (format 2's `==`) have equal canonical texts, and its text as
  written, which a trace reports. -/
  | lit (canon json : String)
  /-- An untyped number that is not an integer (an integer is `int`; `Val.ofRat` chooses). -/
  | rat (q : Rat)
  deriving DecidableEq, Repr, Hashable

/-- A rational as a value: an integer as `int`, any other as `rat`. -/
def Val.ofRat (q : Rat) : Val := if q.den = 1 then .int q.num else .rat q

/-- The number a value holds, if it holds one. -/
def Val.num? : Val → Option Rat
  | .int n => some n
  | .rat q => some q
  | _ => none

/-- `q` lies in the range of untyped numbers, `±(2^53 - 1)`. -/
def inSafe (q : Rat) : Bool := decide (-(maxSafe : Rat) ≤ q) && decide (q ≤ (maxSafe : Rat))

/-- Errors of a step. -/
inductive Err where
  | divZero
  | inexact
  /-- An arithmetic result outside the range of the node's sort. -/
  | overflow
  /-- An operand of an arithmetic node outside the range of the node's sort (format 2: "operand
  … is not a …", Expr.lean:292-293). -/
  | operand
  | absentField (f : Nat)
  | fieldSort (f : Nat)
  | sort
  | shape
  /-- A time at or beyond `2^53` (format 2: "Value time exceeds 2^53."). -/
  | timeBound
  /-- A `reply` to an entry that has no sender (format 2: "Effect replies to …, which has no
  requester.", Format2.lean:1444-1448). -/
  | noRequester
  /-- A reference to nothing: a name that is not a variable, a behaviour with several instances read
  as one, an aggregate of a single behaviour (format 2: an unknown or ambiguous reference). -/
  | unknownRef
  /-- Machine `m` releases `units` units of class `cls` of resource `res` but holds `held`
  (format 2: "Instance … releases … but holds …", Format2.lean:1731-1733). -/
  | release (res m cls units held : Nat)
  /-- A service time of resource `res` at or beyond `2^53` (Format2.lean:1690). -/
  | serviceBound (res : Nat)
  /-- The combined `scale-demand` factor of resource `res`, in lowest terms, at or beyond `2^32`
  (format 2: "Value demand scale of … exceeds 2^32.", Format2.lean `effScale`). -/
  | scaleBound (res : Nat)
  /-- Route `i` (an index of `Sys.routes`) is by a payload field the entry does not have (format 2:
  "Route of … to … needs payload field …", Format2.lean `decideRoutes`). -/
  | routeField (i : Nat)
  /-- Route `i` would create an instance of a keyed behaviour that has all its instances (format
  2: "Behavior … would exceed … instances."). -/
  | routeFull (i : Nat)
  /-- A behaviour with more than one instance read as one (format 2: "Reference … is ambiguous: …
  has … instances.", Format2.lean `resolve`). -/
  | ambiguous
  /-- The key of a keyed instance read at a sort it is not of. -/
  | keySort
  /-- The size of a message sent with event `ev` is `v`, not an integer in `[0, 2^40)` (format 2:
  "Size of emit … must be an integer in [0, 2^40), got …", Format2.lean `sizeOf`). -/
  | size (ev : Nat) (v : Val)
  /-- The computed delay of timer `name` is `v`, not a whole number of at least 0 (format 2:
  "Delay of timer … must be a whole number of at least 0", Format2.lean `delayOf`). -/
  | delay (name : Nat) (v : Val)
  /-- The computed delay of timer `name` is `2^53` base units or more. -/
  | delayBound (name : Nat)
  deriving DecidableEq, Repr

/-- `v` is a value of sort `τ` (for an integer sort: within its range). -/
def Val.fits : Val → Ty → Bool
  | .int v, .int lo hi => decide (lo ≤ v) && decide (v ≤ hi)
  | .int v, .num => decide (-maxSafe ≤ v) && decide (v ≤ maxSafe)
  | .rat q, .num => inSafe q
  | .bool _, .bool => true
  | .str _, .str => true
  | .lit _ _, .lit => true
  | _, _ => false

/-- The same sort, ignoring integer ranges; a number is of the same sort as every numeric sort (a
non-integer that does not fit an integer sort lies outside its values: `overflow`). -/
def Val.sameSort : Val → Ty → Bool
  | .int _, .int _ _ => true
  | .int _, .num => true
  | .rat _, .num => true
  | .rat _, .int _ _ => true
  | .bool _, .bool => true
  | .str _, .str => true
  | .lit _ _, .lit => true
  | _, _ => false

/-- Checks that `v` fits `τ`: an integer out of range is `overflow`, another sort `sort`. -/
def Val.check (τ : Ty) (v : Val) : Except Err Val :=
  if v.fits τ then .ok v else if v.sameSort τ then .error .overflow else .error .sort

/-! ### Arithmetic sorts and operators -/

/-- The sort an arithmetic node computes in: a declared integer type, or none (format 2's `STy`
restricted to arithmetic, Value.lean:201-206; the range of each `IntKind` is `[lo, hi]`). -/
inductive ATy where
  | untyped
  | int (lo hi : Int)
  deriving DecidableEq, Repr

def ATy.lo : ATy → Int
  | .untyped => -maxSafe
  | .int lo _ => lo

def ATy.hi : ATy → Int
  | .untyped => maxSafe
  | .int _ hi => hi

/-- `v` lies in the range of `τ`. -/
@[inline] def ATy.holds (τ : ATy) (v : Int) : Bool :=
  match τ with
  | .untyped => (decide (-2147483647 ≤ v) && decide (v ≤ 2147483647)) || (decide (-maxSafe ≤ v) && decide (v ≤ maxSafe))
  | .int lo hi => decide (lo ≤ v) && decide (v ≤ hi)

/-- `ATy.holds` is the range test; its first disjunct, for an untyped node, only avoids comparing a
small integer with the big bounds `±(2^53 - 1)` at run time. -/
theorem ATy.holds_eq (τ : ATy) (v : Int) : τ.holds v = (decide (τ.lo ≤ v) && decide (v ≤ τ.hi)) := by
  cases τ with
  | untyped =>
    simp only [ATy.holds, ATy.lo, ATy.hi, maxSafe]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
      · exact h
    · exact Or.inr
  | int lo hi => rfl

/-- The sort of the values an arithmetic node of sort `τ` produces. -/
def ATy.ty : ATy → Ty
  | .untyped => Ty.num
  | .int lo hi => .int lo hi

inductive AOp where
  | add | sub | mul | div | mod
  deriving DecidableEq, Repr

/-- The result `r` of an arithmetic operator on `a` and `b` in sort `τ`: format 2's `intResult`
(Expr.lean:289-297), which checks the left operand, then the right one, then the result. -/
@[inline] def checked (τ : ATy) (a b r : Int) : Except Err Val :=
  if !τ.holds a then .error .operand
  else if !τ.holds b then .error .operand
  else if τ.holds r then .ok (.int r) else .error .overflow

/-- The rational result `r` of an untyped operator on `a` and `b`, checked as `checked` checks an
untyped node: operands, then the result, in `±(2^53 - 1)`. -/
@[inline] def ratChecked (a b r : Rat) : Except Err Val :=
  if !inSafe a then .error .operand
  else if !inSafe b then .error .operand
  else if inSafe r then .ok (Val.ofRat r) else .error .overflow

/-- An arithmetic operator in sort `τ` (format 2: Expr.lean:359-364). `/` and `%` by zero are
`divZero` before any range check; `%` is truncated (`Int.tmod`, format 2's `Num.fmod`); a typed `/`
truncates (`Int.tdiv`, format 2's `divIn`); an untyped `/` must be exact. -/
@[inline] def AOp.apply (op : AOp) (τ : ATy) (a b : Int) : Except Err Val :=
  match op with
  | .add => checked τ a b (a + b)
  | .sub => checked τ a b (a - b)
  | .mul => checked τ a b (a * b)
  | .div =>
    if b = 0 then .error .divZero
    else match τ with
      | .untyped => if a.tmod b = 0 then checked τ a b (a.tdiv b) else ratChecked a b ((a : Rat) / (b : Rat))
      | .int _ _ => checked τ a b (a.tdiv b)
  | .mod => if b = 0 then .error .divZero else checked τ a b (a.tmod b)

/-- The remainder of truncating division on rationals, with the sign of the dividend (`b ≠ 0`). -/
def ratMod (a b : Rat) : Rat :=
  let q := a / b
  let t : Int := if q < 0 then -((-q).floor) else q.floor
  a - (t : Rat) * b

/-- An untyped arithmetic operator on numbers of which one at least is not an integer: exact on
rationals, checked in the range of untyped numbers as an integer node is. -/
def ratApply (op : AOp) (a b : Rat) : Except Err Val :=
  match op with
  | .add => ratChecked a b (a + b)
  | .sub => ratChecked a b (a - b)
  | .mul => ratChecked a b (a * b)
  | .div => if b = 0 then .error .divZero else ratChecked a b (a / b)
  | .mod => if b = 0 then .error .divZero else ratChecked a b (ratMod a b)

/-- An arithmetic operator on two values: on two integers `AOp.apply`; on numbers of which one is
not an integer, exact rational arithmetic when the node is untyped, and the error `operand` when it
is typed (a non-integer is not a value of an integer type); on anything else `sort`. -/
@[inline] def arithVals (op : AOp) (τ : ATy) : Val → Val → Except Err Val
  | .int a, .int b => op.apply τ a b
  | x, y => match x.num?, y.num? with
    | some a, some b => match τ with
      | .untyped => ratApply op a b
      | .int _ _ => .error .operand
    | _, _ => .error .sort

/-- A distribution of a sampled delay (docs/simulation.md, "Randomness"). -/
inductive Dist where
  | fixed (v : Nat)
  | choice (vs : List Nat)
  | uniform (lo hi : Nat)
  | table (pts : List (Nat × Nat))
  deriving DecidableEq, Repr, Hashable

/-- The values a distribution can produce: `fixed v` gives `v`, `choice vs` one of `vs`, `uniform lo
hi` any of `lo, …, hi`, and a table any value between the smallest and the largest of its
points. A degenerate distribution (an empty choice, `uniform` with `hi < lo`, an empty table)
has an empty support; `Dist.wf` excludes them and `Sys.WF` refuses a system that has one. -/
def Dist.support : Dist → List Nat
  | .fixed v => [v]
  | .choice vs => vs
  | .uniform lo hi => List.range' lo (hi + 1 - lo)
  | .table pts =>
    match pts.map Prod.snd with
    | [] => []
    | x :: xs => List.range' (xs.foldl min x) (xs.foldl max x + 1 - xs.foldl min x)

/-- A well-formed distribution has a value to draw. -/
def Dist.wf : Dist → Bool
  | .fixed _ => true
  | .choice vs => !vs.isEmpty
  | .uniform lo hi => decide (lo ≤ hi)
  | .table pts => !pts.isEmpty

/-! ### The world: resources (WG-5683)

Format 2's resources (`Exegra.Res`, Resource.lean) in the calculus. A transition's `use`, `acquire`
and `release` effects are operations of the step: phase 2 produces them, per machine and in effect
order, beside the entries it emits, and they are applied to the world after phase 2, in machine
order, by settling each touched resource (format 2's `settle`, Format2.lean:1722-1766). Expressions
read the world from the start of the step, as they read other machines. -/

/-- What a waiting request needs to be answered: its `then` and `refused` events, its evaluated
payload, the demand of a `use` and the demand's draw site (transition and effect of its owner). -/
structure RInfo where
  thenEv : Nat
  refused : Option Nat
  payload : List (Nat × Val)
  demand : Dist
  site : Nat × Nat
  deriving DecidableEq, Repr, Hashable

/-- A request of the calculus: its owner is a machine. -/
abbrev RReq := Res.Req Nat RInfo

/-- A resource's state: capacity, holdings and waiting requests. -/
abbrev RSt := Res.RState Nat RInfo

/-- A resource operation a transition produces in phase 2. -/
inductive WOp where
  /-- A request of `units` units of class `cls` of resource `res` (`use` or `acquire`). -/
  | req (res cls units : Nat) (kind : Res.ReqKind) (info : RInfo)
  /-- A release of `units` acquired units of class `cls` of resource `res`. -/
  | release (res cls units : Nat)
  deriving DecidableEq, Repr, Hashable

/-- What a resource reference reads (format 2's `r.inUse`, `r.waiting`, `r.inUse.c`, `r.waiting.c`,
Format2.lean:1177-1192). -/
inductive RQuery where
  | inUse
  | waiting
  | inUseC (c : Nat)
  | waitingC (c : Nat)
  deriving DecidableEq, Repr

def RQuery.read (q : RQuery) (s : RSt) : Nat :=
  match q with
  | .inUse => Res.heldAll s.holds
  | .waiting => s.waiting.length
  | .inUseC c => Res.heldC s.holds c
  | .waitingC c => Res.waitingC s.waiting c

/-- A message on a link (format 2's `Msg`, Format2.lean:962-971, without its id and sending time:
the trace's bookkeeping numbers the messages). -/
structure Msg where
  event : Nat
  payload : List (Nat × Val)
  size : Nat
  target : Option Nat := none
  sender : Option Nat := none
  deriving DecidableEq, Repr, Hashable

/-- A link's transfer queue (format 2's `LQueue`): the message in transfer, the messages waiting,
and the time of the last delivery (kept on an ordered link). -/
structure LQ where
  inTransfer : Option Msg := none
  waiting : List Msg := []
  last : Option Nat := none
  deriving DecidableEq, Repr, Hashable

/-- What a pending entry is: an event delivery, or one of the world's own entries (format 2's
`EntryKind`, Format2.lean:930-940). An `op` entry is never pending: it is how phase 2 hands an
operation to the commit. -/
inductive EKind where
  | event
  | op (o : WOp)
  /-- The service of `use` request `r` of resource `res` ends. -/
  | serviceDone (res : Nat) (r : RReq) (waited served : Nat)
  /-- Request `req` of resource `res` has waited its class's `maxWait`. -/
  | waitTimeout (res : Nat) (req : Nat)
  /-- The window of resource fault `f` (an index of `Sys.faults`) starts (`on`) or ends (format 2's
  `fault-edge` entry, Format2.lean:2197-2221). -/
  | faultEdge (f : Nat) (on : Bool)
  /-- A message sent over link `link` (an index of `Sys.links`), with fan-out when `fan`: like `op`,
  never pending; it is how phase 2 hands a send to the commit. -/
  | send (link : Nat) (fan : Bool) (m : Msg)
  /-- The transfer of the message in transfer on queue `key` of link `link` ends (format 2's
  `link-done` entry, Format2.lean:2222-2243). The queue key is the receiver with fan-out. -/
  | linkDone (link : Nat) (key : Option Nat)
  /-- The restart of the entry's target, crashed by fault `f` into incarnation `inc` (format 2's
  restart `fault-edge`). -/
  | restart (f inc : Nat)
  deriving DecidableEq, Repr, Hashable

/-- The world: the state of each resource of the system, in declaration order, the id the next
request gets (format 2 uses the request's sequence number; only the order of ids matters), and the
resource faults acting (indices of `Sys.faults`: the untimed ones of the mask, and the windowed ones
whose window has started and not ended; format 2's `Conf.active` with the untimed faults added). -/
structure World where
  res : List RSt := []
  nextReq : Nat := 0
  active : List Nat := []
  /-- The link queues by (link, queue key), in creation order (WG-5683). -/
  links : List ((Nat × Option Nat) × LQ) := []
  deriving DecidableEq, Repr, Hashable

/-- A link (format 2's `LinkIn`, WG-4729): a propagation latency, and with a bandwidth a FIFO
transfer queue, bounded by `bound`; `ordered` keeps deliveries in sending order; `fanout` sends one
message per receiver. `receivers` are the machines of the behaviours whose subject is the link's
target, in behaviour order and instance (slot) order; `perSecond` is the input's time units per
second (1 without). -/
structure Link where
  latency : Dist
  bandwidth : Option Nat := none
  bound : Option Nat := none
  ordered : Bool := false
  fanout : Bool := false
  receivers : List Nat := []
  perSecond : Nat := 1

/-- How a route picks the instance of its behaviour an entry is delivered to (format 2's routes,
Format2.lean `decideRoutes`). The instances are the live machines of the route's group, in group
order (for a keyed behaviour, creation order). -/
inductive RouteBy where
  /-- By payload field `field` of a counted behaviour: instance `hash v % n` of the `n` instances,
  for the field's value `v` (format 2 hashes the value's JSON text with FNV-1a). -/
  | key (field : Nat) (hash : Val → Nat)
  /-- By payload field `field` of a keyed behaviour: the instance whose key is the field's value,
  created in the group's next free slot when there is none. -/
  | keyed (field : Nat)
  /-- Round robin: the instance the route's counter names, then the counter advances. -/
  | roundRobin
  /-- The instance with the fewest units held plus requests waiting on resource `res` (the first
  such); without a resource, the first instance. -/
  | leastBusy (res : Option Nat)
  /-- Any instance: a draw of the step. -/
  | random

/-- A route of event `event` to the behaviour whose instances are the machines `group`. -/
structure Route where
  event : Nat
  group : List Nat
  by_ : RouteBy

/-! ### Signatures, references, expressions -/

/-- The machines of a system, their variables' sorts and their control-state names. -/
structure Sig where
  machines : Nat
  vars : Fin machines → List Ty
  states : Fin machines → List String

/-- An aggregate over the instances of a counted behaviour (format 2's `b.sum.x`, `b.min.x`,
`b.max.x`, Format2.lean:1182-1196). -/
inductive AggOp where
  | sum | min | max
  deriving DecidableEq, Repr

/-- What an expression of machine `me` can read. -/
inductive Ref (S : Sig) (me : Fin S.machines) where
  /-- One of the machine's own variables, as its earlier effects in this transition left it. -/
  | own (v : Fin (S.vars me).length)
  /-- A variable of machine `m`, in the snapshot. -/
  | other (m : Fin S.machines) (v : Fin (S.vars m).length)
  /-- The name of the control state of machine `m`, in the snapshot. -/
  | state (m : Fin S.machines)
  /-- Field `f` of the delivered entry's payload, at sort `τ`. -/
  | field (f : Nat) (τ : Ty)
  /-- The time of the step. -/
  | time
  /-- The number of machines of `group` (the instances of a counted behaviour) whose control state
  is named `name`, in the snapshot (format 2's `b.count.s`). -/
  | count (group : List (Fin S.machines)) (name : String)
  /-- `op` over one integer variable of each machine of `group`, in the snapshot (format 2's
  `b.sum.x`, `b.min.x`, `b.max.x`). -/
  | agg (op : AggOp) (group : List ((m : Fin S.machines) × Fin (S.vars m).length))
  /-- A reference to nothing, read at sort `τ`: evaluating it is the error `unknownRef`
  (`Exegra.Elab` gives it the sort its context needs, so a well-typed system can contain it). -/
  | absent (τ : Ty)
  /-- A count of resource `r` (`RQuery`), in the start-of-step world. -/
  | res (r : Nat) (q : RQuery)
  /-- The one live machine of `group` (the instances of a behaviour, each with the variable read,
  or `none` for its control-state name), read as format 2 reads `b.x` and `b.state`
  (Format2.lean `resolve`): with more than one live machine the error `ambiguous`, with none
  `unknownRef`; at sort `τ`, which every member's variable must have. -/
  | one (group : List ((m : Fin S.machines) × Option (Fin (S.vars m).length))) (τ : Ty)
  /-- `true` when at most one machine of `group` is live, else the error `ambiguous`. Format 2
  resolves every reference of an expression before it evaluates any, so an ambiguous `b.x` fails
  the step even where `&&`, `||` or `=>` does not evaluate it; `Exegra.Elab` puts this check in
  front of such a node. -/
  | uniq (group : List ((m : Fin S.machines) × Option (Fin (S.vars m).length)))
  /-- The key of the own machine (an instance of a keyed behaviour: format 2's `instance`), at
  sort `τ`: a key of another sort is the error `keySort`, a machine without a key `unknownRef`. -/
  | key (τ : Ty)

inductive UOp where
  /-- Unary minus in an arithmetic sort. -/
  | neg (τ : ATy)
  | not
  deriving DecidableEq, Repr

inductive BOp where
  /-- An arithmetic operator in an arithmetic sort. -/
  | arith (op : AOp) (τ : ATy)
  | lt | le | eq | ne
  | and | or | imp
  /-- `+` on a string and a string or a number (format 2's string concatenation, Expr.lean): a
  number is written as JavaScript writes it. -/
  | concat
  deriving DecidableEq, Repr

inductive Expr (S : Sig) (me : Fin S.machines) where
  | val (v : Val)
  | ref (r : Ref S me)
  | un (op : UOp) (a : Expr S me)
  | bin (op : BOp) (a b : Expr S me)

/-! ### Configurations and states -/

/-- A machine at run time: the index of its control state and its variable values. -/
structure MState where
  ctrl : Nat
  vars : List Val
  /-- Whether the machine is an instance: every machine is, except the slots of a keyed behaviour
  that no route has created yet. A machine that is not live takes part in no step and is not
  counted by `Ref.count` or `Ref.agg`. -/
  live : Bool := true
  /-- The key of a keyed instance. -/
  key : Option Val := none
  /-- The incarnation, raised at each crash, and whether the instance is up (not crashed, EX-3). -/
  inc : Nat := 0
  up : Bool := true
  deriving DecidableEq, Repr, Hashable

/-- A pending delivery: its time, its event and its payload fields; the machine it is addressed
to (`none`: every machine); for a timer entry, the timer's name (the entry is then addressed to the
machine that set it); and the faults that already delayed or duplicated it or the entry it was
copied from (format 2 keeps this in a table keyed by sequence number, `delayedBy`,
Format2.lean:2280, 2293, 2139). -/
structure Entry where
  time : Nat
  event : Nat
  payload : List (Nat × Val)
  target : Option Nat := none
  timer : Option Nat := none
  done : List Nat := []
  /-- The machine whose transition emitted the entry, which a `reply` addresses (format 2's
  `Entry.sender`, Format2.lean:1455). -/
  sender : Option Nat := none
  /-- An event delivery, or an entry of the world. -/
  kind : EKind := .event
  /-- The routes decided when the entry was first delivered (`none`: not decided): per route that
  picked an instance, the route's group and the machine it picked. A delayed or duplicated copy
  keeps them. -/
  routes : Option (List (List Nat × Nat)) := none
  /-- The incarnation of the target the entry was made for (a timer, a reply), and of its sender
  (which a reply to it is made for): an entry for an earlier incarnation is stale (EX-3). -/
  inc : Option Nat := none
  senderInc : Option Nat := none
  deriving DecidableEq, Repr, Hashable

/-- A configuration: the time, the machines, the pending entries and, per event, the number of
delivery attempts so far (format 2's `attempts`, Format2.lean:2270-2271). -/
structure Cfg where
  time : Nat
  machines : List MState
  pending : List Entry
  attempts : List Nat := []
  /-- The count past which the attempts of an event are no longer told apart (`none`: never). A
  fault acts on attempt `n` only through `Occ.exactly n`; once a count exceeds every such `n`,
  further attempts match exactly the same faults, so the count is kept at the cap and the state
  space stays finite (WG-5682). `Elab` sets it to the largest `exactly n` of the scenario's faults. -/
  attCap : Option Nat := none
  /-- The resources (WG-5683). -/
  world : World := {}
  /-- The round-robin counter of each route (by index of `Sys.routes`), kept modulo the number of
  the route's instances (format 2 keeps the count itself; only its residue picks an instance). -/
  counters : List Nat := []
  deriving DecidableEq, Repr, Hashable

/-- A state of the transition system: running, or failed with the configuration before the
failing step. Each carries the fault mask, chosen in the initial state and constant. -/
inductive State where
  | run (mask : List Bool) (c : Cfg)
  | err (mask : List Bool) (c : Cfg)
  deriving DecidableEq, Repr, Hashable

def State.ok : State → Bool
  | .run _ _ => true
  | .err _ _ => false

def State.mask : State → List Bool
  | .run m _ => m
  | .err m _ => m

def State.cfg : State → Cfg
  | .run _ c => c
  | .err _ c => c

/-! ### Static typing (sound for evaluation: `Expr.eval_fits`) -/

/-- A numeric sort: an integer sort or the sort of untyped numbers. -/
def Ty.isInt : Ty → Bool
  | .int _ _ => true
  | .num => true
  | _ => false

def Ref.ty? {S : Sig} {me : Fin S.machines} : Ref S me → Option Ty
  | .own v => some ((S.vars me).get v)
  | .other m v => some ((S.vars m).get v)
  | .state _ => some .str
  | .field _ τ => some τ
  | .time => some (.int 0 maxSafe)
  | .absent τ => some τ
  | .res _ _ => some Ty.num
  | .one g τ =>
    if g.all (fun p => match p.2 with
      | some v => (S.vars p.1).get v == τ
      | none => τ == .str) then some τ else none
  | .uniq _ => some .bool
  | .key τ => some τ
  | .count g _ => some (.int 0 g.length)
  | .agg op g =>
    if g.all (fun p => ((S.vars p.1).get p.2).isInt) && (op == .sum || !g.isEmpty) then some Ty.num
    else none

/-- Two sorts are comparable: both numeric, both Booleans or both strings. -/
def Ty.comparable : Ty → Ty → Bool
  | .int _ _, .int _ _ => true
  | .int _ _, .num => true
  | .num, .int _ _ => true
  | .num, .num => true
  | .bool, .bool => true
  | .str, .str => true
  | .lit, .lit => true
  | _, _ => false

/-- The sort of a literal: an integer literal has the one-point range of its value. -/
def Val.ty : Val → Ty
  | .int v => .int v v
  | .rat _ => .num
  | .bool _ => .bool
  | .str _ => .str
  | .lit _ _ => .lit

def BOp.ty? (op : BOp) (a b : Ty) : Option Ty :=
  match op with
  | .arith _ τ => if a.isInt && b.isInt then some τ.ty else none
  | .lt | .le => if a.isInt && b.isInt then some .bool else none
  | .eq | .ne => if a.comparable b then some .bool else none
  | .and | .or | .imp => if a == .bool && b == .bool then some .bool else none
  | .concat => if (a == .str && (b == .str || b.isInt)) || (a.isInt && b == .str) then some .str else none

def Expr.ty? {S : Sig} {me : Fin S.machines} : Expr S me → Option Ty
  | .val v => if v.fits v.ty then some v.ty else none
  | .ref r => r.ty?
  | .un (.neg τ) a => match a.ty? with
    | some υ => if υ.isInt then some τ.ty else none
    | none => none
  | .un .not a => match a.ty? with
    | some .bool => some .bool
    | _ => none
  | .bin op a b => match a.ty?, b.ty? with
    | some τ, some υ => op.ty? τ υ
    | _, _ => none

/-! ### Evaluation -/

/-- What an expression is evaluated against: the snapshot (the start-of-step machines and time),
the machine's own state as its earlier effects left it, and the payload of the delivered entry. -/
structure Ctx where
  snap : List MState
  time : Nat
  own : MState
  payload : List (Nat × Val)
  /-- The start-of-step world. -/
  world : World := {}

/-- The value of field `f` of a payload. -/
def lookupField (f : Nat) : List (Nat × Val) → Option Val
  | [] => none
  | (g, v) :: rest => if f = g then some v else lookupField f rest

/-- Element `i` of a list, or the error `shape`. -/
@[inline] def at? {β : Type} (l : List β) (i : Nat) : Except Err β :=
  match l[i]? with
  | some x => .ok x
  | none => .error .shape

/-- The number of machines of `g` whose control state in `snap` is named `name`. -/
def countIn (S : Sig) (snap : List MState) (name : String) : List (Fin S.machines) → Except Err Nat
  | [] => .ok 0
  | m :: g => match at? snap m.val with
    | .error e => .error e
    | .ok x => match at? (S.states m) x.ctrl with
      | .error e => .error e
      | .ok nm => match countIn S snap name g with
        | .error e => .error e
        | .ok k => .ok (if x.live ∧ nm = name then k + 1 else k)

/-- The values of the variables `g` names in `snap`, every one a number; a value of another sort is
`sort`. -/
def intsIn {S : Sig} (snap : List MState) : List ((m : Fin S.machines) × Fin (S.vars m).length) →
    Except Err (List Val)
  | [] => .ok []
  | p :: g => match at? snap p.1.val with
    | .error e => .error e
    | .ok x => match at? x.vars p.2.val with
      | .error e => .error e
      | .ok v => match v.num? with
        | some _ => match intsIn snap g with
          | .error e => .error e
          | .ok ns => .ok (if x.live then v :: ns else ns)
        | none => .error .sort

/-- What `Ref.one` reads of machine state `x` of machine `m`: a variable, or the name of its
control state. -/
def oneAt (S : Sig) (m : Fin S.machines) (x : MState) : Option (Fin (S.vars m).length) → Except Err Val
  | some v => at? x.vars v.val
  | none => match at? (S.states m) x.ctrl with
    | .ok nm => .ok (.str nm)
    | .error e => .error e

/-- What `Ref.one` reads of each live machine of `g` in `snap`. -/
def oneIn (S : Sig) (snap : List MState) :
    List ((m : Fin S.machines) × Option (Fin (S.vars m).length)) → Except Err (List Val)
  | [] => .ok []
  | p :: g => match at? snap p.1.val with
    | .error e => .error e
    | .ok x => match oneAt S p.1 x p.2 with
      | .error e => .error e
      | .ok v => match oneIn S snap g with
        | .error e => .error e
        | .ok vs => .ok (if x.live then v :: vs else vs)

/-- The integers of a list of values, when every one is an integer. -/
def allInts : List Val → Option (List Int)
  | [] => some []
  | .int n :: vs => (allInts vs).map (n :: ·)
  | _ :: _ => none

def ratMin (a b : Rat) : Rat := if b < a then b else a
def ratMax (a b : Rat) : Rat := if b > a then b else a

/-- An aggregate of integers, checked in the range of untyped numbers. -/
def AggOp.applyInt : AggOp → List Int → Except Err Val
  | .sum, ns => Val.check Ty.num (.int (ns.foldl (· + ·) 0))
  | .min, [] => .error .unknownRef
  | .min, n :: ns => Val.check Ty.num (.int (ns.foldl Min.min n))
  | .max, [] => .error .unknownRef
  | .max, n :: ns => Val.check Ty.num (.int (ns.foldl Max.max n))

/-- An aggregate of rationals, checked in the range of untyped numbers. -/
def AggOp.applyRat : AggOp → List Rat → Except Err Val
  | .sum, ns => Val.check Ty.num (Val.ofRat (ns.foldl (· + ·) 0))
  | .min, [] => .error .unknownRef
  | .min, n :: ns => Val.check Ty.num (Val.ofRat (ns.foldl ratMin n))
  | .max, [] => .error .unknownRef
  | .max, n :: ns => Val.check Ty.num (Val.ofRat (ns.foldl ratMax n))

/-- An aggregate of numbers, checked in the range of untyped numbers: on integers in integer
arithmetic, otherwise on rationals. The minimum or maximum of no value is `unknownRef` (format 2
gives `null`): a keyed behaviour may have no instance yet. -/
def AggOp.apply (op : AggOp) (vs : List Val) : Except Err Val :=
  match allInts vs with
  | some ns => op.applyInt ns
  | none => op.applyRat (vs.filterMap Val.num?)

/-- A payload field is read at its sort: a value that does not fit it (another sort, or an integer
outside its range) is the error `fieldSort`. -/
@[inline] def Ref.eval {S : Sig} {me : Fin S.machines} (cx : Ctx) : Ref S me → Except Err Val
  | .own v => at? cx.own.vars v.val
  | .other m v => match at? cx.snap m.val with
    | .ok ms => at? ms.vars v.val
    | .error e => .error e
  | .state m => match at? cx.snap m.val with
    | .ok ms => match at? (S.states m) ms.ctrl with
      | .ok name => .ok (.str name)
      | .error e => .error e
    | .error e => .error e
  | .field f τ => match lookupField f cx.payload with
    | none => .error (.absentField f)
    | some v => if v.fits τ then .ok v else .error (.fieldSort f)
  | .time => .ok (.int cx.time)
  | .count g name => match countIn S cx.snap name g with
    | .ok k => .ok (.int k)
    | .error e => .error e
  | .agg op g => match intsIn cx.snap g with
    | .ok ns => op.apply ns
    | .error e => .error e
  | .absent _ => .error .unknownRef
  | .res r q => match cx.world.res[r]? with
    | some s => Val.check Ty.num (.int (q.read s))
    | none => .error .unknownRef
  | .one g _ => match oneIn S cx.snap g with
    | .ok [] => .error .unknownRef
    | .ok [v] => .ok v
    | .ok (_ :: _ :: _) => .error .ambiguous
    | .error e => .error e
  | .uniq g => match oneIn S cx.snap g with
    | .ok (_ :: _ :: _) => .error .ambiguous
    | .ok _ => .ok (.bool true)
    | .error e => .error e
  | .key τ => match cx.own.key with
    | some v => if v.fits τ then .ok v else .error .keySort
    | none => .error .unknownRef

@[inline] def UOp.apply : UOp → Val → Except Err Val
  | .neg τ, .int v => checked τ v 0 (-v)
  | .neg .untyped, .rat q => ratChecked q 0 (-q)
  | .neg (.int _ _), .rat _ => .error .operand
  | .not, .bool b => .ok (.bool (!b))
  | _, _ => .error .sort

/-- Equality of values (format 2's `==`): JSON constants by their canonical texts, other values
by value. -/
def Val.equiv : Val → Val → Bool
  | .lit a _, .lit b _ => a == b
  | a, b => a == b

/-- A strict binary operator on two values (every operator except `and`, `or`, `imp`). -/
@[inline] def BOp.apply : BOp → Val → Val → Except Err Val
  | .arith op τ, x, y => arithVals op τ x y
  | .lt, .int a, .int b => .ok (.bool (decide (a < b)))
  | .le, .int a, .int b => .ok (.bool (decide (a ≤ b)))
  | .lt, x, y => match x.num?, y.num? with
    | some a, some b => .ok (.bool (decide (a < b)))
    | _, _ => .error .sort
  | .le, x, y => match x.num?, y.num? with
    | some a, some b => .ok (.bool (decide (a ≤ b)))
    | _, _ => .error .sort
  | .eq, a, b => if Val.sameSort a b.ty then .ok (.bool (a.equiv b)) else .error .sort
  | .ne, a, b => if Val.sameSort a b.ty then .ok (.bool (!a.equiv b)) else .error .sort
  | .concat, .str x, .str y => .ok (.str (x ++ y))
  | .concat, .str x, y => match y.num? with
    | some q => .ok (.str (x ++ Exegra.Num.jsNumberToString q))
    | none => .error .sort
  | .concat, x, .str y => match x.num? with
    | some q => .ok (.str (Exegra.Num.jsNumberToString q ++ y))
    | none => .error .sort
  | _, _, _ => .error .sort

/-- Evaluation. `and`, `or` and `imp` short-circuit: the right operand is not evaluated, and so
cannot fail, when the left one decides the result. -/
def Expr.eval {S : Sig} {me : Fin S.machines} (cx : Ctx) : Expr S me → Except Err Val
  | .val v => .ok v
  | .ref r => r.eval cx
  | .un op a => match a.eval cx with
    | .ok v => op.apply v
    | .error e => .error e
  | .bin .and a b => match a.eval cx with
    | .ok (.bool false) => .ok (.bool false)
    | .ok (.bool true) => match b.eval cx with
      | .ok (.bool q) => .ok (.bool q)
      | .ok _ => .error .sort
      | .error e => .error e
    | .ok _ => .error .sort
    | .error e => .error e
  | .bin .or a b => match a.eval cx with
    | .ok (.bool true) => .ok (.bool true)
    | .ok (.bool false) => match b.eval cx with
      | .ok (.bool q) => .ok (.bool q)
      | .ok _ => .error .sort
      | .error e => .error e
    | .ok _ => .error .sort
    | .error e => .error e
  | .bin .imp a b => match a.eval cx with
    | .ok (.bool false) => .ok (.bool true)
    | .ok (.bool true) => match b.eval cx with
      | .ok (.bool q) => .ok (.bool q)
      | .ok _ => .error .sort
      | .error e => .error e
    | .ok _ => .error .sort
    | .error e => .error e
  | .bin op a b => match a.eval cx, b.eval cx with
    | .ok x, .ok y => op.apply x y
    | .error e, _ => .error e
    | .ok _, .error e => .error e

/-! ### Effects, transitions, faults, systems -/

/-- The bound on times: format 2 fails a step that schedules an entry at `2^53` or later
(Format2.lean:1320, 1449, 1532, 2131, 2283). -/
def timeLimit : Nat := 9007199254740992

/-- The delay of a timer: fixed, or an expression of a whole number of `scale` base units each,
evaluated when the timer is set (format 2's `{expr, scale}`). -/
inductive Delay (S : Sig) (me : Fin S.machines) where
  | fixed (n : Nat)
  | expr (x : Expr S me) (scale : Nat)

instance {S : Sig} {me : Fin S.machines} {n : Nat} : OfNat (Delay S me) n := ⟨.fixed n⟩

/-- A computed delay from its value (format 2's `delayOf`). -/
def delayVal (name scale : Nat) (v : Val) : Except Err Nat :=
  match v.num? with
  | some q =>
    if q.den == 1 && decide (0 ≤ q) then
      if q.num.toNat * scale < timeLimit then .ok (q.num.toNat * scale) else .error (.delayBound name)
    else .error (.delay name v)
  | none => .error (.delay name v)

/-- The delay of timer `name` in context `cx`. -/
def Delay.eval {S : Sig} {me : Fin S.machines} (cx : Ctx) (name : Nat) : Delay S me → Except Err Nat
  | .fixed n => .ok n
  | .expr x scale => match x.eval cx with
    | .error err => .error err
    | .ok v => delayVal name scale v

inductive Effect (S : Sig) (me : Fin S.machines) where
  /-- Set one of the machine's own variables. -/
  | set (v : Fin (S.vars me).length) (rhs : Expr S me)
  /-- Emit `event`, `after` time units from now, with the given payload fields. -/
  | emit (event : Nat) (after : Nat) (payload : List (Nat × Expr S me))
  /-- (Re)set the machine's timer `name`: drop its pending entry, if any, and queue `event`
  `after` time units from now, addressed to this machine (format 2's `timer` effect,
  Format2.lean:1527-1543). -/
  | timer (name : Nat) (after : Delay S me) (event : Nat) (payload : List (Nat × Expr S me))
  /-- Cancel the machine's timer `name` (Format2.lean:1544-1547). -/
  | cancel (name : Nat)
  /-- Emit `event` to the sender of the delivered entry (format 2's `emit` with `"target":
  "reply"`, Format2.lean:1444-1448). -/
  | reply (event : Nat) (after : Nat) (payload : List (Nat × Expr S me))
  /-- Request `units` units of class `cls` of resource `res` (format 2's `use` or `acquire`,
  Format2.lean:1491-1507): an operation of the step, applied to the world after phase 2. `site` is
  the transition and effect index, the draw site of a `use`'s demand. -/
  | request (res cls units : Nat) (kind : Res.ReqKind) (thenEv : Nat) (refused : Option Nat)
      (demand : Dist) (site : Nat × Nat) (payload : List (Nat × Expr S me))
  /-- Release `units` acquired units of class `cls` of resource `res` (format 2's `release`). -/
  | release (res cls units : Nat)
  /-- Send `event` over link `link` (format 2's `emit` with `via`, Format2.lean:1513-1549), with
  fan-out when `fan` (or when the link fans out), to the sender of the delivered entry when
  `reply`. The message's size is `size` (none: 0), checked to be an integer in `[0, 2^40)` when
  `checked` (an expression; a drawn size is not checked). The send is applied after phase 2, in
  effect order with the emits. -/
  | send (event link : Nat) (fan reply : Bool) (size : Option (Expr S me)) (checked : Bool)
      (payload : List (Nat × Expr S me))

/-- A transition of machine `me`: from control state `src`, on `event`, when `guard` holds, run
`effects` in order and move to `dst`. A `faultOnly` transition is a candidate only while an active
`enable` fault targets it (Format2.lean:1242-1244). -/
structure Trans (S : Sig) (me : Fin S.machines) where
  src : Fin (S.states me).length
  dst : Fin (S.states me).length
  event : Nat
  guard : Expr S me
  effects : List (Effect S me)
  faultOnly : Bool := false

/-- The fault kinds of format 2's event and transition faults (Format2.lean:2098-2140, 1231-1258,
2375-2376). `lose` acts as `drop`, `retry` as `delay`. -/
inductive FKind where
  | drop | lose | delay | retry | duplicate | enable | disable | inject
  /-- The resource faults (Format2.lean:179-180, 1594-1633): `set-capacity`, `set-class-limit`,
  `collapse-classes`, `scale-demand`, `replace-demand`. -/
  | setCapacity | setClassLimit | collapse | scaleDemand | replaceDemand
  /-- `crash-instance` and `crash-node` (its edge at `at_` stops the machines of `targets`), and
  `pause-instance` (the machine of `targets` handles nothing during `window`) (EX-3). -/
  | crash | pause
  deriving DecidableEq, Repr

/-- A resource fault kind. -/
def FKind.isRes : FKind → Bool
  | .setCapacity | .setClassLimit | .collapse | .scaleDemand | .replaceDemand => true
  | _ => false

/-- Which delivery attempts of the event a fault acts on (`Occurrence`, Input.lean:61-73). -/
inductive Occ where
  | any
  | exactly (n : Nat)
  | never
  deriving DecidableEq, Repr

def Occ.matches : Occ → Nat → Bool
  | .any, _ => true
  | .exactly n, k => n == k
  | .never, _ => false

/-- A fault. `event` is the event a delivery fault acts on or an `inject` fault injects; `targets`
the transitions (machine, index) an `enable`/`disable` fault acts on; `by_` the delay of a
`delay`, `retry` or `duplicate`; `window` the times of the delivered entry it acts at; `at_` and
`payload` the time and payload of an injected entry. -/
structure Fault where
  kind : FKind
  event : Nat := 0
  targets : List (Nat × Nat) := []
  occ : Occ := .any
  by_ : Nat := 0
  window : Option (Nat × Option Nat) := none
  at_ : Nat := 0
  payload : List (Nat × Val) := []
  /-- The resource a resource fault acts on, and the class of a `set-class-limit`. -/
  res : Nat := 0
  cls : Nat := 0
  /-- The capacity a `set-capacity` sets, the limit a `set-class-limit` sets. -/
  capacity : Nat := 0
  limit : Nat := 0
  /-- The factor `num / den` of a `scale-demand`. -/
  num : Nat := 1
  den : Nat := 1
  /-- The effect of the transitions `targets` whose demand a `replace-demand` replaces with
  `demand`. -/
  effect : Nat := 0
  demand : Dist := .fixed 0
  /-- A crash's restart delay, the event it broadcasts (with `payload`) when it stops one, and the
  initial state of each machine it stops, which a restart brings back. -/
  restart : Option Nat := none
  notify : Option Nat := none
  inits : List (Nat × MState) := []
  deriving DecidableEq, Repr

/-- The fault acts on an entry of time `t` (`FaultIn.actsAt`, Format2.lean:150-153). -/
def Fault.actsAt (f : Fault) (t : Nat) : Bool :=
  match f.window with
  | none => true
  | some (a, u) => decide (a ≤ t) && (u.all fun u => decide (t < u))

/-- The fault, of one of `kinds`, acts on attempt `att` of event `ev` delivered at time `t`
(`faultMatches`, Format2.lean:2098-2099). -/
def Fault.hits (f : Fault) (kinds : List FKind) (ev att t : Nat) : Bool :=
  decide (f.kind ∈ kinds) && f.event == ev && f.occ.matches att && f.actsAt t

/-- The fault, of kind `k`, targets transition `i` of machine `m` at time `t` (`targeting`,
Format2.lean:1231-1232). -/
def Fault.targets? (f : Fault) (k : FKind) (m i t : Nat) : Bool :=
  f.kind == k && decide ((m, i) ∈ f.targets) && f.actsAt t

/-! ### Resource faults (WG-5683)

The resource as the acting faults leave it (format 2's `effCapacity`, `effDecl`, `effScale`,
`effDemand`, Format2.lean:1594-1633): for `set-capacity`, `set-class-limit` (per class) and
`replace-demand` the last acting fault decides; `scale-demand` factors multiply; `collapse-classes`
collapses while any acts. -/

/-- The capacity of resource `ri` (declared as `d`) under the acting faults `fs`. -/
def effCap (fs : List Fault) (ri : Nat) (d : Res.ResourceDecl) : Nat :=
  ((fs.filter fun f => f.kind == .setCapacity && f.res == ri).getLast?.map (·.capacity)).getD d.capacity

/-- Resource `ri` (declared as `d`) as the acting faults `fs` leave it: class limits set, or
collapsed into one strict FIFO queue with no reservation, class limit or class bound. -/
def effDecl (fs : List Fault) (ri : Nat) (d : Res.ResourceDecl) : Res.ResourceDecl :=
  let classes := d.classes.mapIdx fun j cl =>
    match (fs.filter fun f => f.kind == .setClassLimit && f.res == ri && f.cls == j).getLast? with
    | some f => { cl with limit := some f.limit }
    | none => cl
  if fs.any (fun f => f.kind == .collapse && f.res == ri) then
    { d with byPriority := false, strict := true,
             classes := classes.map fun cl => { cl with reserved := 0, limit := none, queueBound := none } }
  else { d with classes }

/-- The combined `scale-demand` factor of resource `ri` under `fs`, in lowest terms; `none` when a
term reaches `2^32`. -/
def effScale (fs : List Fault) (ri : Nat) : Option (Nat × Nat) :=
  let p := fs.foldl (fun (p : Nat × Nat) f =>
    if f.kind == .scaleDemand && f.res == ri then (p.1 * f.num, p.2 * f.den) else p) (1, 1)
  let g := Nat.gcd p.1 p.2
  if p.1 / g ≥ 4294967296 || p.2 / g ≥ 4294967296 then none else some (p.1 / g, p.2 / g)

/-- The demand the `use` of machine `m` at draw site `site` (transition, effect) draws from: the
last acting `replace-demand` of the site, else its own demand `d`. -/
def effDemand (fs : List Fault) (m : Nat) (site : Nat × Nat) (d : Dist) : Dist :=
  ((fs.filter fun f => f.kind == .replaceDemand && decide ((m, site.1) ∈ f.targets) &&
      f.effect == site.2).getLast?.map (·.demand)).getD d

/-- The effect with its delay replaced (an `emit` or a `timer`; other effects are unchanged). -/
def Effect.withAfter {S : Sig} {me : Fin S.machines} (a : Nat) : Effect S me → Effect S me
  | .emit ev _ pl => .emit ev a pl
  | .timer n (.fixed _) ev pl => .timer n (.fixed a) ev pl
  | .reply ev _ pl => .reply ev a pl
  /- A sampled `set` (format 2's `sample`, WG-5683): an integer literal at a draw site is the drawn
  value. -/
  | .set v (.val (.int _)) => .set v (.val (.int a))
  /- A drawn size (format 2's `size` distribution, stream `size:{site}`). -/
  | .send ev l f r (some (.val (.int _))) false pl => .send ev l f r (some (.val (.int a))) false pl
  | e => e

/-- A system: a signature, the transitions of each machine in declaration order, the initial
configuration (the scenario's entries), the faults it may run with, and the time after which
nothing is delivered (`stopAt`). -/
structure Sys where
  sig : Sig
  trans : (m : Fin sig.machines) → List (Trans sig m)
  init : Cfg
  faults : List Fault := []
  stopAt : Option Nat := none
  /-- The sampled delays (M2.8): the `emit` or `timer` effect number `j` of transition `i` of
  machine `m` takes its `after` from a draw of the distribution given, instead of from the
  effect's own `after`. Draw slot `k` of a label belongs to the `k`-th entry of this list. -/
  samples : List (Nat × Nat × Nat × Dist) := []
  /-- The resources, in declaration order (WG-5683). -/
  resources : List Res.ResourceDecl := []
  /-- The routes, in format 2's decision order (WG-5683). -/
  routes : List Route := []
  /-- The links, in declaration order (WG-5683). -/
  links : List Link := []

/-- The distributions of a system's sampled delays, in draw-slot order. -/
def Sys.dists (sys : Sys) : List Dist := sys.samples.map (fun s => s.2.2.2)

/-- The draw of the sampled effect `j` of transition `i` of machine `m`, if it is one. -/
def Sys.siteDraw (sys : Sys) (ds : List Nat) (m i j : Nat) : Option Nat :=
  (sys.samples.findIdx? (fun s => s.1 == m && s.2.1 == i && s.2.2.1 == j)).bind (fun k => ds[k]?)

/-- The system with every sampled delay replaced by the draw `ds` gives it. The signature, the
initial configuration, the faults, `stopAt` and the shape of every transition are those of `sys`:
the delivery of a label with draws `ds` is the delivery in `sys.resolve ds`. -/
def Sys.resolve (sys : Sys) (ds : List Nat) : Sys :=
  { sys with
    trans := fun m => (sys.trans m).mapIdx (fun i t =>
      { t with effects := t.effects.mapIdx (fun j eff =>
          match sys.siteDraw ds m.val i j with
          | some a => eff.withAfter a
          | none => eff) }) }

/-- The faults active under `mask`, with their indices, in order. -/
def Sys.active (sys : Sys) (mask : List Bool) : List (Nat × Fault) :=
  ((List.range sys.faults.length).zip sys.faults).filter (fun p => mask.getD p.1 false)

/-- A transition chosen to fire in a step: the machine and the index of its transition. -/
structure Winner (sys : Sys) where
  mach : Fin sys.sig.machines
  idx : Fin (sys.trans mach).length

/-- What a winner's effects produce besides its new state: the entries it emitted, in emission
order, and the names of its timers it set or cancelled. -/
abbrev Out := List Entry × List Nat

/-- The output of phase 2, one block per winner that fired, tagged with its machine. -/
abbrev Emitted := List (Nat × Out)

/-! ### One step -/

/-- The context of machine state `own` for the step delivering `e` from configuration `c`. -/
def ctxOf (c : Cfg) (e : Entry) (own : MState) : Ctx :=
  { snap := c.machines, time := c.time, own := own, payload := e.payload, world := c.world }

/-- The entry by which machine `m` hands operation `o` to the commit. -/
def opEntry (c : Cfg) (m : Nat) (o : WOp) : Entry :=
  { time := c.time, event := 0, payload := [], sender := some m, kind := .op o }

def evalPayload {S : Sig} {me : Fin S.machines} (cx : Ctx) :
    List (Nat × Expr S me) → Except Err (List (Nat × Val))
  | [] => .ok []
  | (f, x) :: rest => match x.eval cx with
    | .error err => .error err
    | .ok v => match evalPayload cx rest with
      | .error err => .error err
      | .ok vs => .ok ((f, v) :: vs)

/-- The size of a message from the value `v`: a non-negative integer, below `2^40` when `checked`
(format 2's `sizeOf`). -/
def sizeOfVal (checked : Bool) (ev : Nat) (v : Val) : Except Err Nat :=
  match v with
  | .int n => if 0 ≤ n ∧ (checked = false ∨ n < 1099511627776) then .ok n.toNat else .error (.size ev v)
  | _ => .error (.size ev v)

/-- The size of a message sent with event `ev`: `0` without a size expression. -/
def sizeOfE {S : Sig} {me : Fin S.machines} (cx : Ctx) (ev : Nat) (checked : Bool) :
    Option (Expr S me) → Except Err Nat
  | none => .ok 0
  | some x => match x.eval cx with
    | .error err => .error err
    | .ok v => sizeOfVal checked ev v

/-- The target of a send: for a reply, the sender of the delivered entry (format 2: "Effect replies
to …, which has no requester." when it has none). -/
def replyTo (reply : Bool) (e : Entry) : Except Err (Option Nat) :=
  if reply then
    match e.sender with
    | none => .error .noRequester
    | some to => .ok (some to)
  else .ok none

/-- The entry by which machine `m` hands a send of `msg` over link `l` to the commit. -/
def sendEntry (c : Cfg) (m l : Nat) (fan : Bool) (msg : Msg) : Entry :=
  { time := c.time, event := 0, payload := [], sender := some m, kind := .send l fan msg }

/-- Runs effects in order. Each reads the snapshot of `c` for other machines and time, and `own`
as the earlier effects left it; it writes only `own`, the entries it emits and its own timers. A
timer entry survives only if no later effect of the transition sets or cancels the same timer. -/
def runEffects {S : Sig} {me : Fin S.machines} (c : Cfg) (e : Entry) :
    List (Effect S me) → MState → Except Err (MState × Out)
  | [], own => .ok (own, [], [])
  | .set v rhs :: rest, own =>
    match rhs.eval (ctxOf c e own) with
    | .error err => .error err
    | .ok x => match Val.check ((S.vars me).get v) x with
      | .error err => .error err
      | .ok x =>
        if v.val < own.vars.length then
          runEffects c e rest { own with vars := own.vars.set v.val x }
        else .error .shape
  | .emit ev after pl :: rest, own =>
    if timeLimit ≤ c.time + after then .error .timeBound else
    match evalPayload (ctxOf c e own) pl with
    | .error err => .error err
    | .ok vs => match runEffects c e rest own with
      | .error err => .error err
      | .ok (st, outs, tn) =>
        .ok (st, { time := c.time + after, event := ev, payload := vs, sender := some me.val,
                   senderInc := some own.inc } :: outs, tn)
  | .timer n after ev pl :: rest, own =>
    match after.eval (ctxOf c e own) n with
    | .error err => .error err
    | .ok d =>
    if timeLimit ≤ c.time + d then .error .timeBound else
    match evalPayload (ctxOf c e own) pl with
    | .error err => .error err
    | .ok vs => match runEffects c e rest own with
      | .error err => .error err
      | .ok (st, outs, tn) =>
        let ent : Entry :=
          { time := c.time + d, event := ev, payload := vs, target := some me.val, timer := some n,
            inc := some own.inc }
        .ok (st, (if n ∈ tn then outs else ent :: outs), n :: tn)
  | .cancel n :: rest, own =>
    match runEffects c e rest own with
    | .error err => .error err
    | .ok (st, outs, tn) => .ok (st, outs, n :: tn)
  | .reply ev after pl :: rest, own =>
    if timeLimit ≤ c.time + after then .error .timeBound else
    match evalPayload (ctxOf c e own) pl with
    | .error err => .error err
    | .ok vs => match e.sender with
      | none => .error .noRequester
      | some to => match runEffects c e rest own with
        | .error err => .error err
        | .ok (st, outs, tn) =>
          .ok (st, { time := c.time + after, event := ev, payload := vs, target := some to,
                     sender := some me.val, inc := e.senderInc, senderInc := some own.inc } :: outs, tn)
  | .request res cls units kind thenEv refused demand site pl :: rest, own =>
    match evalPayload (ctxOf c e own) pl with
    | .error err => .error err
    | .ok vs => match runEffects c e rest own with
      | .error err => .error err
      | .ok (st, outs, tn) =>
        .ok (st, opEntry c me.val (.req res cls units kind
          { thenEv, refused, payload := vs, demand, site }) :: outs, tn)
  | .release res cls units :: rest, own =>
    match runEffects c e rest own with
    | .error err => .error err
    | .ok (st, outs, tn) => .ok (st, opEntry c me.val (.release res cls units) :: outs, tn)
  | .send ev l fan rep size chk pl :: rest, own =>
    match sizeOfE (ctxOf c e own) ev chk size with
    | .error err => .error err
    | .ok sz => match evalPayload (ctxOf c e own) pl with
      | .error err => .error err
      | .ok vs => match replyTo rep e with
        | .error err => .error err
        | .ok tg => match runEffects c e rest own with
          | .error err => .error err
          | .ok (st, outs, tn) =>
            .ok (st, sendEntry c me.val l fan
              { event := ev, payload := vs, size := sz, target := tg, sender := some me.val } :: outs, tn)

/-- Fires winner `w` from its machine state `own`: the effects, then the move to `dst`. It reads
only `own` and the snapshot `c`. -/
def fireOne (sys : Sys) (c : Cfg) (e : Entry) (w : Winner sys) (own : MState) :
    Except Err (MState × Out) :=
  let t := (sys.trans w.mach).get w.idx
  match runEffects c e t.effects own with
  | .error err => .error err
  | .ok (st, out) => .ok ({ st with ctrl := t.dst.val }, out)

/-- Phase 2: the winners fire in list order, each from its machine as the list `ms` holds it, and
each writes its result back into `ms`. Other machines are read from the snapshot `c` only. What
each winner emits is returned as a block tagged with its machine. -/
def phase2 (sys : Sys) (c : Cfg) (e : Entry) :
    List (Winner sys) → List MState → Except Err (List MState × Emitted)
  | [], ms => .ok (ms, [])
  | w :: ws, ms =>
    match ms[w.mach.val]? with
    | none => .error .shape
    | some own =>
      match fireOne sys c e w own with
      | .error err => .error err
      | .ok (st, out) =>
        match phase2 sys c e ws (ms.set w.mach.val st) with
        | .error err => .error err
        | .ok (ms', outs) => .ok (ms', (w.mach.val, out) :: outs)

/-- For contrast, the calculus's model of today's rule (format 1 and format 2): each winner reads
other machines from the configuration being written, `ms`, as earlier winners left it. It is not
linked to `Exegra.V2` by any theorem. -/
def phase2Next (sys : Sys) (c : Cfg) (e : Entry) :
    List (Winner sys) → List MState → Except Err (List MState × Emitted)
  | [], ms => .ok (ms, [])
  | w :: ws, ms =>
    match ms[w.mach.val]? with
    | none => .error .shape
    | some own =>
      match fireOne sys { c with machines := ms } e w own with
      | .error err => .error err
      | .ok (st, out) =>
        match phase2Next sys c e ws (ms.set w.mach.val st) with
        | .error err => .error err
        | .ok (ms', outs) => .ok (ms', (w.mach.val, out) :: outs)

/-- The list `[0, …, n - 1]` of `Fin n`, by structural recursion (so that kernel evaluation unfolds
it). -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.succ_pos n⟩ :: (finList n).map Fin.succ

/-- The first transition of machine `m`, among the candidate indices `is`, that leaves `own`'s
control state on the delivered event, is a candidate (not `faultOnly`, or enabled by an active
fault), whose guard evaluates to `true` on the snapshot and that no active fault disables (format
2's `scan`, Format2.lean:1235-1258: the guard is evaluated before the disabling faults are
consulted). A guard that fails, or yields a non-Boolean, is an error. -/
def scan (sys : Sys) (act : List (Nat × Fault)) (c : Cfg) (e : Entry) (m : Fin sys.sig.machines)
    (own : MState) : List (Fin (sys.trans m).length) → Except Err (Option (Fin (sys.trans m).length))
  | [] => .ok none
  | i :: is =>
    let t := (sys.trans m).get i
    if t.src.val = own.ctrl ∧ t.event = e.event then
      if t.faultOnly && !(act.any fun p => p.2.targets? .enable m.val i.val e.time) then
        scan sys act c e m own is
      else
        match t.guard.eval (ctxOf c e own) with
        | .ok (.bool true) =>
          if act.any (fun p => p.2.targets? .disable m.val i.val e.time) then scan sys act c e m own is
          else .ok (some i)
        | .ok (.bool false) => scan sys act c e m own is
        | .ok _ => .error .sort
        | .error err => .error err
    else scan sys act c e m own is

/-- Phase 1 for machine `m`: its winning transition, if any, with guards on the snapshot. -/
def choose (sys : Sys) (act : List (Nat × Fault)) (c : Cfg) (e : Entry) (m : Fin sys.sig.machines) :
    Except Err (Option (Winner sys)) :=
  match at? c.machines m.val with
  | .error err => .error err
  | .ok own => match scan sys act c e m own (finList (sys.trans m).length) with
    | .error err => .error err
    | .ok none => .ok none
    | .ok (some i) => .ok (some { mach := m, idx := i })

/-- Phase 1 over the machines `ms`, in list order. -/
def winnersOf (sys : Sys) (act : List (Nat × Fault)) (c : Cfg) (e : Entry) :
    List (Fin sys.sig.machines) → Except Err (List (Winner sys))
  | [] => .ok []
  | m :: ms => match choose sys act c e m with
    | .error err => .error err
    | .ok w => match winnersOf sys act c e ms with
      | .error err => .error err
      | .ok ws => .ok (match w with | some w => w :: ws | none => ws)

/-- The machines an entry is delivered to, in index order: its target, or every machine, except
that of the group of each route decided for it only the machine the route picked. -/
def addressed (n : Nat) (e : Entry) : List (Fin n) :=
  (finList n).filter (fun m => e.target.all (· == m.val) &&
    (e.routes.getD []).all (fun r => !(r.1.contains m.val) || r.2 == m.val))

/-- Machine `m` is live in `ms` (a machine outside the list counts as live, so that reading it is
the error `shape`). -/
def liveAt (ms : List MState) (m : Nat) : Bool := (ms[m]?.map (·.live)).getD true

/-- Machine `m` is paused at time `t` by an acting `pause` fault (EX-3). -/
def pausedAt (act : List (Nat × Fault)) (m t : Nat) : Bool :=
  act.any fun p => p.2.kind == .pause && p.2.targets.any (·.1 == m) && p.2.actsAt t

/-- Entry `e` reaches machine `m` (EX-3): the machine is up, not paused, and the entry was not made
for an earlier incarnation of it (format 2: a down or stale target is dropped, a paused one
deferred). -/
def reachAt (act : List (Nat × Fault)) (ms : List MState) (e : Entry) (m : Nat) : Bool :=
  (ms[m]?.map fun x => x.up && e.inc.all (· == x.inc)).getD true && !pausedAt act m e.time

/-- The winners of a step, in machine-index order: of the addressed machines that are live and
that the entry reaches. -/
def winners (sys : Sys) (act : List (Nat × Fault)) (c : Cfg) (e : Entry) :
    Except Err (List (Winner sys)) :=
  winnersOf sys act c e ((addressed sys.sig.machines e).filter
    (fun m => liveAt c.machines m.val && reachAt act c.machines e m.val))

/-- The first acting pause fault on machine `m` at time `t`, with its index. -/
def pauseOf (act : List (Nat × Fault)) (m t : Nat) : Option (Nat × Fault) :=
  act.find? fun p => p.2.kind == .pause && p.2.targets.any (·.1 == m) && p.2.actsAt t

/-- The parts of entry `e` a pause defers (EX-3, format 2's `deferTo`): for each acting pause, in
fault order, of a machine the entry addresses that is live, up and not stale for it, a copy of the
entry targeted at that machine at the end of the pause's window. -/
def pauseCopies (act : List (Nat × Fault)) (ms : List MState) (n : Nat) (e : Entry) : List Entry :=
  act.filterMap fun p =>
    match p.2.targets with
    | [(m, _)] =>
      if p.2.kind == .pause && (pauseOf act m e.time).map (·.1) == some p.1 &&
          (addressed n e).any (·.val == m) then
        match ms[m]? with
        | some x =>
          if x.live && x.up && e.inc.all (· == x.inc) then
            let u := (p.2.window.bind (·.2)).getD 0
            some { e with time := if e.time ≤ u ∧ u < timeLimit then u else e.time, target := some m,
                          routes := none, inc := some x.inc }
          else none
        | none => none
      else none
    | _ => none

/-- The entries machine `m` emitted, or none. -/
def blockOf (m : Nat) : Emitted → List Entry
  | [] => []
  | (i, out) :: bs => if i = m then out.1 else blockOf m bs

/-- The emitted entries of a system of `n` machines in machine-index order, whatever the order of
the blocks. -/
def inMachineOrder (n : Nat) (bs : Emitted) : List Entry :=
  (List.range n).flatMap (fun m => blockOf m bs)

/-- The timers (machine, name) the winners set or cancelled. -/
def touchedOf (bs : Emitted) : List (Nat × Nat) :=
  bs.flatMap (fun b => b.2.2.map (fun n => (b.1, n)))

/-- A pending entry is the entry of one of the timers `ts`. -/
def isTimerOf (ts : List (Nat × Nat)) (x : Entry) : Bool :=
  match x.target, x.timer with
  | some m, some n => decide ((m, n) ∈ ts)
  | _, _ => false

/-- Inserts `e` before the first entry of `q` whose time is later than its own. On a queue sorted
by time this is the position format 2's `insertE` (Format2.lean:1022-1025) gives: after every entry
of no later time. -/
def insertByTime (q : List Entry) (e : Entry) : List Entry :=
  match q with
  | [] => [e]
  | x :: xs => if e.time < x.time then e :: x :: xs else x :: insertByTime xs e

/-- The configuration after a delivery from `c0` (time advanced, delivered entry removed) whose
phase 2 gave `r`: the machines phase 2 left, and the pending entries of the timers the winners set
or cancelled removed. The emitted entries are inserted by settling (`settleOut`), in machine-index
order and effect order with the sends (format 2 inserts them during phase 2, Format2.lean
`insertE`). -/
def Cfg.commit (_n : Nat) (c0 : Cfg) (ms : List MState) (bs : Emitted) : Cfg :=
  { c0 with machines := ms, pending := c0.pending.filter (fun x => !isTimerOf (touchedOf bs) x) }

/-- An event entry (not an operation or an entry of the world). -/
def Entry.isEvent (x : Entry) : Bool := x.kind == .event

/-- `c` with the emitted entries of `outs` inserted by time, in order. -/
def Cfg.putAll (c : Cfg) (outs : List Entry) : Cfg :=
  { c with pending := (outs.filter Entry.isEvent).foldl insertByTime c.pending }

/-- The commit with the emitted entries inserted: what a delivery of a system without resources or
links leaves (`settleOut_nil`). -/
def Cfg.commitE (n : Nat) (c0 : Cfg) (ms : List MState) (bs : Emitted) : Cfg :=
  (c0.commit n ms bs).putAll (inMachineOrder n bs)

def afterPhase2 (sys : Sys) (c0 : Cfg) : Except Err (List MState × Emitted) → Except Err Cfg
  | .error err => .error err
  | .ok (ms, bs) => .ok (c0.commit sys.sig.machines ms bs)

/-- `c` with entry `x` inserted into its pending list by time. -/
def Cfg.enq (c : Cfg) (x : Entry) : Cfg := { c with pending := insertByTime c.pending x }

/-- The number of earlier delivery attempts of event `ev`. -/
def Cfg.attemptsOf (c : Cfg) (ev : Nat) : Nat := c.attempts.getD ev 0

/-- `l` with element `i` set to `v`, padded with zeros. -/
def setAt (l : List Nat) (i v : Nat) : List Nat :=
  if i < l.length then l.set i v else l ++ List.replicate (i - l.length) 0 ++ [v]

/-- The attempt counts after one more attempt of event `ev`: advanced, unless the count has
reached the cap (`Cfg.attCap`), where it stays. -/
def Cfg.bumpAttempts (c : Cfg) (ev : Nat) : List Nat :=
  match c.attCap with
  | none => setAt c.attempts ev (c.attemptsOf ev + 1)
  | some k => if c.attemptsOf ev < k then setAt c.attempts ev (c.attemptsOf ev + 1) else c.attempts

/-- `c` with the entry `e` at index `k` taken for delivery: the time advanced to the entry's, the
entry removed, the attempt count of its event advanced. -/
def Cfg.pop (c : Cfg) (k : Nat) (e : Entry) : Cfg :=
  { c with time := e.time, pending := c.pending.eraseIdx k,
           attempts := c.bumpAttempts e.event }

/-- An operation on an instance (EX-3): the crash edge of fault `f`, which stops the machines `ms`
(each that is live and up: down, incarnation raised, its timers removed, its restart queued after
`restart`) and broadcasts `notify` when it stopped one; or the restart of machine `m` crashed into
incarnation `inc`, which comes back up as `init` (format 2's `crashStep` and `restartStep`). -/
inductive IOp where
  | crash (f : Nat) (ms : List Nat) (restart : Option Nat) (notify : Option (Nat × List (Nat × Val)))
  | restart (m inc : Nat) (init : MState)

/-- Stop machine `m` for crash fault `fi` (EX-3), when it is live and up: down, incarnation raised,
its timers removed, its restart queued `restart` later. The flag says whether it stopped. -/
def Cfg.crashOne (c : Cfg) (fi m : Nat) (restart : Option Nat) : Except Err (Cfg × Bool) :=
  match c.machines[m]? with
  | some x =>
    if x.live && x.up then
      let c1 : Cfg := { c with machines := c.machines.set m { x with up := false, inc := x.inc + 1 },
                               pending := c.pending.filter (fun y => !(y.target == some m && y.timer.isSome)) }
      match restart with
      | none => .ok (c1, true)
      | some d =>
        if timeLimit ≤ c.time + d then .error .timeBound
        else .ok (c1.enq { time := c.time + d, event := 0, payload := [], target := some m,
                           kind := .restart fi (x.inc + 1) }, true)
    else .ok (c, false)
  | none => .ok (c, false)

/-- Stop the machines `ms` in order; the flag says whether one stopped. -/
def Cfg.crashAll (c : Cfg) (fi : Nat) (restart : Option Nat) : List Nat → Bool → Except Err (Cfg × Bool)
  | [], any => .ok (c, any)
  | m :: ms, any => match c.crashOne fi m restart with
    | .error err => .error err
    | .ok (c', b) => c'.crashAll fi restart ms (any || b)

/-- An operation on an instance, applied to the configuration. -/
def Cfg.instOp (c : Cfg) : IOp → Except Err Cfg
  | .crash fi ms r n => match c.crashAll fi r ms false with
    | .error err => .error err
    | .ok (c1, any) => match n with
      | some (ev, pl) => if any then .ok (c1.enq { time := c.time, event := ev, payload := pl }) else .ok c1
      | none => .ok c1
  | .restart m k init => match c.machines[m]? with
    | some x =>
      if !x.up && x.inc == k then .ok { c with machines := c.machines.set m { init with inc := x.inc, up := true } }
      else .ok c
    | none => .ok c

def varsFitb : List Ty → List Val → Bool
  | [], [] => true
  | τ :: ts, v :: vs => v.fits τ && varsFitb ts vs
  | _, _ => false

/-- The instances of a group: its live machines, in group order. -/
def instsOf (ms : List MState) (g : List Nat) : List Nat :=
  g.filter (fun m => (ms[m]?.map (·.live)).getD false)

/-- Queue `(l, k)` of world `w` (empty when it has none). -/
def World.lq (w : World) (l : Nat) (k : Option Nat) : LQ :=
  ((w.links.find? (·.1 == (l, k))).map (·.2)).getD {}

/-- `w` with queue `(l, k)` set to `q` (appended when it has none, format 2's `setLQueue`). -/
def World.setLq (w : World) (l : Nat) (k : Option Nat) (q : LQ) : World :=
  if w.links.any (·.1 == (l, k)) then
    { w with links := w.links.map fun p => if p.1 == (l, k) then ((l, k), q) else p }
  else { w with links := w.links ++ [((l, k), q)] }

/-- The delivery entry of message `m` at `t`. -/
def propEntry (t : Nat) (m : Msg) : Entry :=
  { time := t, event := m.event, payload := m.payload, target := m.target, sender := m.sender }

/-! ### Settling the world (WG-5683)

After phase 2 the step's resource operations, in machine order and effect order, are applied to the
world: each resource that has an operation (or that the step otherwise touched) is settled, in
declaration order, as format 2's `settleOne` does (Format2.lean:1722-1766): releases, then
enqueues, then grants, then bounds. Settling is split in two. `settle` is a function of the world
alone and produces the new world and the list of its actions on the queue, in format 2's order: the
answers and wait-timeout entries it inserts, the wait-timeout entries it removes, the records it
reports, a failure, and for each granted `use` a *hole*: the service-done entry whose time needs a
draw of the request's demand. `fill` then performs the actions with the step's world draws, one per
hole in order. The holes are the step's **draw program**: a label's world draws must be one per
hole, each in the support of the hole's demand (`DrawsFit`). -/


/-- The operations of phase 2's output, tagged with the machine that produced them, in machine
order and, within a machine, in effect order. -/
def opsIn (outs : List Entry) : List (Nat × WOp) :=
  outs.filterMap fun x => match x.kind, x.sender with
    | .op o, some m => some (m, o)
    | _, _ => none

/-- The operations of phase 2's output in machine order. -/
def opsOf (n : Nat) (bs : Emitted) : List (Nat × WOp) := opsIn (inMachineOrder n bs)

/-- The resource an operation is on. -/
def WOp.res : WOp → Nat
  | .req r .. => r
  | .release r .. => r

/-- A record of settling, which the trace reports (format 2's resource records). -/
inductive Note where
  | released (res cls units : Nat)
  | enqueued (res : Nat) (r : RReq)
  | granted (res : Nat) (r : RReq) (waited : Nat)
  | removed (res : Nat) (r : RReq) (waited : Nat)
  | completed (res : Nat) (r : RReq) (waited served : Nat)
  | timedOut (res : Nat) (r : RReq) (waited : Nat)
  /-- Link records (format 2's `LinkRec`): message `m` queued on queue `(l, k)`, lost from it,
  starting its transfer, or done with its transfer (its propagation is the `prop` action). -/
  | lqueued (l : Nat) (k : Option Nat) (m : Msg)
  | llost (l : Nat) (k : Option Nat) (m : Msg) (oldest : Bool)
  | lstarted (l : Nat) (k : Option Nat) (m : Msg)
  | ltransferred (l : Nat) (k : Option Nat) (m : Msg)

/-- An action of settling on the queue. `ins res rid outcome e` inserts the answer or wait-timeout
entry `e` of request `rid` (`outcome` is format 2's source outcome); `hole` inserts the service-done
entry of `use` request `r`, after a service time drawn from `demand` (its own, or the one a
`replace-demand` fault puts in its place) and scaled by `num/den`; `rm` removes request `rid`'s
wait-timeout entry; `note` reports; `fail` ends the step. -/
inductive Act where
  | ins (res rid : Nat) (outcome : String) (e : Entry)
  | hole (res : Nat) (r : RReq) (demand : Dist) (waited num den : Nat)
  | rm (res rid : Nat)
  | note (n : Note)
  | fail (err : Err)
  /-- Insert entry `e`: an entry phase 2 emitted, or a link's `link-done` entry. -/
  | put (e : Entry)
  /-- Propagate message `m` of queue `(l, k)` (format 2's `propagate`, Format2.lean:1364-1379): its
  delivery after a latency drawn from `lat` (a hole), on an `ordered` link no earlier than the
  queue's last delivery, which it then becomes. -/
  | prop (l : Nat) (k : Option Nat) (ordered : Bool) (lat : Dist) (m : Msg)
  /-- An operation on an instance (crash or restart). -/
  | inst (o : IOp)

/-- The draw site of the latency of link `l` (a site no transition has, so that the run's book can
name its stream, format 2's `latency:{link}`). -/
def linkSite (l : Nat) : Nat × Nat × Nat := (l, 1, 4294967296)

/-- The draws a list of actions needs: the demand of each hole, with its draw site (owner,
transition, effect), and the latency of each propagation, in order, up to the first failure (the
step ends there). -/
def holesOf : List Act → List ((Nat × Nat × Nat) × Dist)
  | [] => []
  | .hole _ r d _ _ _ :: as => ((r.owner, r.info.site.1, r.info.site.2), d) :: holesOf as
  | .prop l _ _ d _ :: as => (linkSite l, d) :: holesOf as
  | .fail _ :: _ => []
  | _ :: as => holesOf as

/-- The values a world draw of `d` may take: its support, or `0` for a distribution that has none
(format 2 draws `0` from an empty choice, Format2.lean:1130-1144). -/
def Dist.drawSupport (d : Dist) : List Nat :=
  match d.support with
  | [] => [0]
  | s => s

/-- The world draws fit the draw program: one per hole, each a value its demand may take. -/
def DrawsFit (ds : List Nat) (hs : List ((Nat × Nat × Nat) × Dist)) : Prop :=
  ds.length = hs.length ∧ ∀ p ∈ ds.zip hs, p.1 ∈ p.2.2.drawSupport

instance (ds : List Nat) (hs : List ((Nat × Nat × Nat) × Dist)) : Decidable (DrawsFit ds hs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The identifier of a payload field name (`Exegra.V2.Elab.strId`). -/
def nameId (s : String) : Nat := s.foldl (fun acc c => acc * 1114113 + c.toNat + 1) 0

/-- `fs` with field `k` set to `v`: in place when present, else appended (format 2's `objInsert`). -/
def objIns (fs : List (Nat × Val)) (k : Nat) (v : Val) : List (Nat × Val) :=
  if fs.any (·.1 == k) then fs.map (fun p => if p.1 == k then (k, v) else p) else fs ++ [(k, v)]

/-- The id of class `c` of a resource (`"default"` when it has none). -/
def classId (d : Res.ResourceDecl) (c : Nat) : String := ((d.classAt? c).map (·.id)).getD "default"

/-- The entry answering request `r` with event `ev` at `now`, targeted at its owner: its payload,
then `resource`, `class` and the `extra` fields (format 2's `answer`, Format2.lean:1654-1665). -/
def answerEntry (now : Nat) (d : Res.ResourceDecl) (r : RReq) (ev : Nat)
    (extra : List (String × Val)) : Entry :=
  { time := now, event := ev, target := some r.owner,
    payload := ([("resource", Val.str d.id), ("class", .str (classId d r.cls))] ++ extra).foldl
      (fun acc (k, v) => objIns acc (nameId k) v) r.info.payload }

/-- The releases of a resource, in effect order: a release of more units than the owner holds of
the class fails the step. The flag says whether settling stops. -/
def releasesOf (ri : Nat) : List (Nat × Nat × Nat) → RSt → List Act → RSt × List Act × Bool
  | [], s, acts => (s, acts, false)
  | (m, c, n) :: rest, s, acts =>
    let held := Res.heldBy s.holds m c
    if held < n then (s, acts ++ [.fail (.release ri m c n held)], true)
    else releasesOf ri rest { s with holds := Res.consume m c n s.holds } (acts ++ [.note (.released ri c n)])

/-- The enqueues of a resource, in effect order: each request gets the next id, joins the waiting
list at `now`, and gets a wait-timeout entry when its class has a `maxWait`. -/
def enqueuesOf (now ri : Nat) (d : Res.ResourceDecl) :
    List (Nat × Nat × Nat × Res.ReqKind × RInfo) → RSt → Nat → List Act → RSt × Nat × List Act × Bool
  | [], s, k, acts => (s, k, acts, false)
  | (m, c, n, kind, info) :: rest, s, k, acts =>
    let r : RReq := { id := k, owner := m, cls := c, units := n, since := now, kind, info }
    let s := { s with waiting := s.waiting ++ [r] }
    let acts := acts ++ [.note (.enqueued ri r)]
    match (d.classAt? c).bind (·.maxWait) with
    | some mw =>
      if timeLimit ≤ now + mw then (s, k + 1, acts ++ [.fail .timeBound], true)
      else enqueuesOf now ri d rest s (k + 1)
        (acts ++ [.ins ri k "wait-timeout" { time := now + mw, event := 0, payload := [], kind := .waitTimeout ri k }])
    | none => enqueuesOf now ri d rest s (k + 1) acts

/-- The grants of a resource, in grant order, under the acting faults `fs` (format 2's
`applyGrants`, Format2.lean:1672-1702): a `use`'s service time is drawn from its effective demand
and scaled by the demand factor and the `scale-demand` factor. -/
def grantsOf (fs : List Fault) (now ri : Nat) (d : Res.ResourceDecl) : List (Res.Out Nat RInfo) → List Act
  | [] => []
  | .granted r occ :: rest =>
    let waited := now - r.since
    [Act.rm ri r.id] ++
      (match r.kind with
       | .use =>
         let (num, den) := d.demandFactor.at occ
         match effScale fs ri with
         | none => [Act.fail (.scaleBound ri)]
         | some (sn, sd) => [Act.hole ri r (effDemand fs r.owner r.info.site r.info.demand) waited (num * sn) (den * sd)]
       | .acquire => [Act.ins ri r.id "granted" (answerEntry now d r r.info.thenEv [("waited", .int waited)])]) ++
      [Act.note (.granted ri r waited)] ++ grantsOf fs now ri d rest
  | _ :: rest => grantsOf fs now ri d rest

/-- The requests a bound removed, in removal order (format 2's `applyRemoved`,
Format2.lean:1704-1720). -/
def removedOf (now ri : Nat) (d : Res.ResourceDecl) : List RReq → List Act
  | [] => []
  | r :: rest =>
    let waited := now - r.since
    let reason : Option String := match d.overflow with
      | .refuse => some "bound"
      | .drop => none
      | .shedOldest => some "shed"
    [Act.rm ri r.id] ++
      (match reason, r.info.refused with
       | some why, some ev =>
         [Act.ins ri r.id "refused" (answerEntry now d r ev [("waited", .int waited), ("reason", .str why)])]
       | _, _ => []) ++
      [Act.note (.removed ri r waited)] ++ removedOf now ri d rest

/-- Settle resource `ri` (declared as `d`) with its operations, under the acting faults `fs`:
releases, enqueues, grants and bounds (these two of the resource as `fs` leave it, `effDecl`).
The flag says whether settling stops (a failure). -/
def settleOne (fs : List Fault) (now ri : Nat) (d : Res.ResourceDecl) (ops : List (Nat × WOp)) (w : World) :
    World × List Act × Bool :=
  match w.res[ri]? with
  | none => (w, [], false)
  | some s =>
    -- the capacity in effect (format 2 sets it at each edge of a `set-capacity` window)
    let s0 := { s with capacity := effCap fs ri d }
    let rels := ops.filterMap fun (m, o) => match o with
      | .release r c n => if r == ri then some (m, c, n) else none
      | _ => none
    let reqs := ops.filterMap fun (m, o) => match o with
      | .req r c n kind info => if r == ri then some (m, c, n, kind, info) else none
      | _ => none
    let r1 := releasesOf ri rels s0 []
    if r1.2.2 then (w, r1.2.1, true) else
    let r2 := enqueuesOf now ri d reqs r1.1 w.nextReq r1.2.1
    if r2.2.2.2 then (w, r2.2.2.1, true) else
    let r3 := Res.grantLoop (effDecl fs ri d) r2.1.waiting.length r2.1 []
    let r4 := Res.bounds (effDecl fs ri d) r3.1.waiting
    ({ w with res := w.res.set ri { r3.1 with waiting := r4.1 }, nextReq := r2.2.1 },
      r2.2.2.1 ++ grantsOf fs now ri d r3.2 ++ removedOf now ri d r4.2, false)

/-- Settle the resources of `rs` (with their indices) that have an operation or are `touched`,
in declaration order, stopping at a failure. -/
def settleAll (fs : List Fault) (now : Nat) (ops : List (Nat × WOp)) (touched : List Nat) :
    List (Nat × Res.ResourceDecl) → World → List Act → World × List Act
  | [], w, acts => (w, acts)
  | (ri, d) :: rest, w, acts =>
    if touched.contains ri || ops.any (fun p => p.2.res == ri) then
      let (w', acts', stop) := settleOne fs now ri d ops w
      if stop then (w', acts ++ acts') else settleAll fs now ops touched rest w' (acts ++ acts')
    else settleAll fs now ops touched rest w acts

/-- The resource faults acting in world `w`, in fault order. -/
def Sys.acting (sys : Sys) (w : World) : List Fault :=
  ((List.range sys.faults.length).zip sys.faults).filterMap fun p =>
    if w.active.contains p.1 then some p.2 else none

/-- **Settling**: the world after the operations `ops` (and the `touched` resources) are settled
at `now`, under the resource faults acting in `w`, and the actions on the queue, in order. -/
def settle (sys : Sys) (now : Nat) (ops : List (Nat × WOp)) (touched : List Nat) (w : World) :
    World × List Act :=
  settleAll (sys.acting w) now ops touched ((List.range sys.resources.length).zip sys.resources) w []

/-! ### Links (WG-5683)

Format 2 applies a send during phase 2, in effect order (Format2.lean:1513-1549, `sendMsg`): its
entries are inserted into the queue interleaved with the emits. The calculus applies the step's
emits and sends after phase 2, in machine order and effect order (`outActs`), before settling the
resources: an emit is an inserted entry; a send goes to propagation (a hole: its latency is a world
draw) or starts its transfer (a `link-done` entry) or waits, by the state of its queue, which is
threaded from send to send. -/

/-- Message `m` starts its transfer on queue `(li, k)` of link `L` at `now` (format 2's
`startTransfer`): its `link-done` entry at `now + ⌈size · perSecond / bandwidth⌉`. The flag says
whether the step fails. -/
def startOf (L : Link) (li : Nat) (k : Option Nat) (m : Msg) (now : Nat) (w : World) :
    World × List Act × Bool :=
  let bw := L.bandwidth.getD 1
  let tt := (m.size * L.perSecond + bw - 1) / bw
  if timeLimit ≤ now + tt then (w, [.fail .timeBound], true)
  else (w.setLq li k { w.lq li k with inTransfer := some m },
    [.put { time := now + tt, event := 0, payload := [], kind := .linkDone li k }, .note (.lstarted li k m)],
    false)

/-- Send message `m` on queue `(li, k)` of link `L` at `now` (format 2's `sendMsg`): without a
bandwidth, or with size 0 on a link that is not ordered, straight to propagation; else it starts
its transfer when the queue is idle, or waits. Beyond the bound the newest waiting message is lost,
with fan-out the oldest. -/
def sendOne (L : Link) (li : Nat) (fan : Bool) (k : Option Nat) (m : Msg) (now : Nat) (w : World) :
    World × List Act × Bool :=
  if L.bandwidth.isNone || (!L.ordered && m.size == 0) then (w, [.prop li k L.ordered L.latency m], false)
  else
    let q := w.lq li k
    if q.inTransfer.isNone then startOf L li k m now w
    else
      let ws := q.waiting ++ [m]
      let kept : List Msg × List Msg := match L.bound with
        | some b => if b < ws.length then (if fan then (ws.drop 1, ws.take 1) else (ws.dropLast, ws.drop (ws.length - 1)))
                    else (ws, [])
        | none => (ws, [])
      (w.setLq li k { q with waiting := kept.1 },
        Act.note (.lqueued li k m) :: kept.2.map (fun x => Act.note (.llost li k x fan)), false)

/-- Sends message `m` to each receiver `(queue key, target)` in order, stopping at a failure. -/
def sendTo (L : Link) (li : Nat) (fan : Bool) (now : Nat) (m : Msg) :
    List (Option Nat × Option Nat) → World → List Act → World × List Act × Bool
  | [], w, acts => (w, acts, false)
  | (k, tg) :: rest, w, acts =>
    let r := sendOne L li fan k { m with target := tg } now w
    if r.2.2 then (r.1, acts ++ r.2.1, true) else sendTo L li fan now m rest r.1 (acts ++ r.2.1)

/-- The receivers of a send over link `L`: with fan-out, every live receiver (queue key and target
the receiver, format 2's `fanReceivers`); else the message's own target on the link's one queue. -/
def receiversOf (L : Link) (fan : Bool) (ms : List MState) (m : Msg) : List (Option Nat × Option Nat) :=
  if fan then (instsOf ms L.receivers).map (fun r => (some r, some r)) else [(none, m.target)]

/-- The emits and sends of phase 2's output `outs` (in machine order, effect order) applied at
`now`, with the machines `ms`: the world (its link queues) and the actions, stopping at a failure.
A send over a link the system does not have does nothing. -/
def outActs (links : List Link) (now : Nat) (ms : List MState) : List Entry → World → List Act → World × List Act
  | [], w, acts => (w, acts)
  | x :: xs, w, acts =>
    match x.kind with
    | .event => outActs links now ms xs w (acts ++ [.put x])
    | .send li fan m =>
      match links[li]? with
      | none => outActs links now ms xs w acts
      | some L =>
        let r := sendTo L li (fan || L.fanout) now m (receiversOf L (fan || L.fanout) ms m) w acts
        if r.2.2 then (r.1, r.2.1) else outActs links now ms xs r.1 r.2.1
    | _ => outActs links now ms xs w acts

/-- **Settling a delivery**: phase 2's output `outs` (in machine order) applied at `now` with the
machines `ms` after phase 2: the emits and sends (`outActs`), then the resources (`settle`). -/
def settleOut (sys : Sys) (now : Nat) (ms : List MState) (outs : List Entry) (w : World) : World × List Act :=
  ((settle sys now (opsIn outs) [] (outActs sys.links now ms outs w []).1).1,
   (outActs sys.links now ms outs w []).2 ++ (settle sys now (opsIn outs) [] (outActs sys.links now ms outs w []).1).2)

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- The delivery time of a message of queue `(l, k)` propagated with latency `d`: on an ordered
link, no earlier than the queue's last delivery. -/
def Cfg.propTime (c : Cfg) (l : Nat) (k : Option Nat) (ord : Bool) (d : Nat) : Nat :=
  if ord then max (c.time + d) ((c.world.lq l k).last.getD 0) else c.time + d

/-- `c` with message `m` of queue `(l, k)` delivered at `t`: its entry inserted, and on an ordered
link `t` kept as the queue's last delivery. -/
def Cfg.propagate (c : Cfg) (l : Nat) (k : Option Nat) (ord : Bool) (t : Nat) (m : Msg) : Cfg :=
  { c.enq (propEntry t m) with
    world := if ord then c.world.setLq l k { c.world.lq l k with last := some t } else c.world }

/-- Performs the actions in order on `c`, with world draws `ds`, one per hole: a hole's service
time is `⌈draw · num / den⌉`, `serviceBound` at or beyond `2^53`, and its entry `timeBound` at or
beyond `2^53` (Format2.lean:1690-1691). -/
def fill (c : Cfg) : List Act → List Nat → Except Err Cfg
  | [], _ => .ok c
  | .ins _ _ _ e :: as, ds => fill (c.enq e) as ds
  | .hole ri r _ waited num den :: as, ds =>
    let served := ceilDiv (ds.headD 0 * num) den
    if timeLimit ≤ served then .error (.serviceBound ri)
    else if timeLimit ≤ c.time + served then .error .timeBound
    else fill (c.enq { time := c.time + served, event := 0, payload := [],
                       kind := .serviceDone ri r waited served }) as ds.tail
  | .rm ri rid :: as, ds =>
    fill { c with pending := c.pending.filter (fun x => x.kind != .waitTimeout ri rid) } as ds
  | .note _ :: as, ds => fill c as ds
  | .fail err :: _, _ => .error err
  | .put e :: as, ds => fill (c.enq e) as ds
  | .prop l k ord _ m :: as, ds =>
    if timeLimit ≤ c.propTime l k ord (ds.headD 0) then .error .timeBound
    else fill (c.propagate l k ord (c.propTime l k ord (ds.headD 0)) m) as ds.tail
  | .inst o :: as, ds => match c.instOp o with
    | .error err => .error err
    | .ok c' => fill c' as ds

/-- `c` with the world entry `e` taken: the time advanced to the entry's and the entry removed (a
world entry is not an attempt of an event). -/
def Cfg.popW (c : Cfg) (e : Entry) : Cfg :=
  { c with time := e.time, pending := c.pending.erase e }

/-- A resource fault that acts in the system: one on a resource of the system, or a `replace-demand`
(which names a `use` effect, so the system has a resource). -/
def Sys.edgeOk (sys : Sys) (f : Fault) : Bool :=
  f.kind.isRes && ((f.kind == .replaceDemand && !sys.resources.isEmpty) || (sys.resources[f.res]?).isSome)

theorem edgeOk_nil_res {sys : Sys} (h : sys.resources = []) (f : Fault) : sys.edgeOk f = false := by
  simp [Sys.edgeOk, h]

/-- The acting faults after the edge of fault `fi` (`on`: its window starts), out of `n` faults,
in fault order (format 2's `stepHead` for a `fault-edge`, Format2.lean:2198-2201). -/
def edgeActive (n fi : Nat) (on : Bool) (active : List Nat) : List Nat :=
  (List.range n).filter fun i => (i == fi && on) || (i != fi && active.contains i)

/-- Machine state `x` fits machine `m` of the signature: one of its control states, one value of
the declared sort per variable. -/
def Sys.fitsAt (sys : Sys) (m : Nat) (x : MState) : Bool :=
  (finList sys.sig.machines).any fun j =>
    j.val == m && decide (x.ctrl < (sys.sig.states j).length) && varsFitb (sys.sig.vars j) x.vars

/-- The world's own step for its entry `e`, from `c0` (`e` taken): format 2's `stepHead` for a
`service-done` or `wait-timeout` entry (Format2.lean:2253-2280). A service that ends releases its
units and answers with the request's `then` event; a request that times out leaves the waiting list
and is answered with its `refused` event, if any. Then the resource is settled. The edge of a
resource fault's window (`fault-edge`, Format2.lean:2197-2221) starts or ends the fault's action and
settles its resource (whose capacity in effect `settleOne` takes from the acting faults). -/
def worldStepR (sys : Sys) (c0 : Cfg) (e : Entry) : World × List Act :=
  match e.kind with
  | .serviceDone ri r waited served =>
    match sys.resources[ri]?, c0.world.res[ri]? with
    | some d, some s =>
      let w := { c0.world with res := c0.world.res.set ri { s with holds := Res.endService r.id s.holds } }
      let pre := [Act.ins ri r.id "completed"
          (answerEntry c0.time d r r.info.thenEv [("waited", .int waited), ("served", .int served)]),
        Act.note (.completed ri r waited served)]
      let (w', acts) := settle sys c0.time [] [ri] w
      (w', pre ++ acts)
    | _, _ => (c0.world, [])
  | .waitTimeout ri rid =>
    match sys.resources[ri]?, c0.world.res[ri]? with
    | some d, some s =>
      match s.waiting.find? (·.id == rid) with
      | none => (c0.world, [])
      | some r =>
        let w := { c0.world with res := c0.world.res.set ri { s with waiting := s.waiting.filter (·.id != rid) } }
        let waited := c0.time - r.since
        let pre := (match r.info.refused with
          | some ev => [Act.ins ri rid "refused"
              (answerEntry c0.time d r ev [("waited", .int waited), ("reason", .str "timeout")])]
          | none => []) ++ [Act.note (.timedOut ri r waited)]
        let (w', acts) := settle sys c0.time [] [ri] w
        (w', pre ++ acts)
    | _, _ => (c0.world, [])
  | .faultEdge fi on =>
    match sys.faults[fi]? with
    | none => (c0.world, [])
    | some f =>
      if sys.edgeOk f then
        let w0 := { c0.world with active := edgeActive sys.faults.length fi on c0.world.active }
        match sys.resources[f.res]? with
        | some _ => settle sys c0.time [] [f.res] w0
        | none => (w0, [])
      else (c0.world, [])
  | .linkDone li k =>
    match sys.links[li]? with
    | none => (c0.world, [])
    | some L =>
      let q := c0.world.lq li k
      match q.inTransfer with
      | none => (c0.world, [])
      | some m =>
        let pre := [Act.note (.ltransferred li k m), Act.prop li k L.ordered L.latency m]
        match q.waiting with
        | m' :: rest =>
          let r := startOf L li k m' c0.time (c0.world.setLq li k { q with inTransfer := none, waiting := rest })
          (r.1, pre ++ r.2.1)
        | [] => (c0.world.setLq li k { q with inTransfer := none }, pre)
  | _ => (c0.world, [])

/-- The instance operations of a world entry: a crash edge or a restart (EX-3): the edge of a crash stops its machines
(an edge addressed to a machine does nothing); a restart brings its target back. -/
def Sys.instActs (sys : Sys) (e : Entry) : List Act :=
  match e.kind with
  | .faultEdge fi on =>
    match sys.faults[fi]? with
    | none => []
    | some f =>
      if sys.edgeOk f then []
      else if f.kind == .crash && on && e.target.isNone then
        [.inst (.crash fi (f.targets.map (·.1)) f.restart (f.notify.map fun ev => (ev, f.payload)))]
      else []
  | .restart fi k =>
    match sys.faults[fi]?, e.target with
    | some f, some m =>
      if f.kind == .crash then
        match f.inits.lookup m with
        | some x => if sys.fitsAt m x then [.inst (.restart m k x)] else []
        | none => []
      else []
    | _, _ => []
  | _ => []

/-- The world's step for entry `e`: its resources and links (`worldStepR`), then its operations on
instances. -/
def worldStep (sys : Sys) (c0 : Cfg) (e : Entry) : World × List Act :=
  ((worldStepR sys c0 e).1, (worldStepR sys c0 e).2 ++ sys.instActs e)

/-- Settles after a committed delivery (`c1` is the commit) with world draws `ds`: `none` when the
draws do not fit the holes. -/
def settleFill (sys : Sys) (c1 : Cfg) (outs : List Entry) (ds : List Nat) : Option (Except Err Cfg) :=
  if DrawsFit ds (holesOf (settleOut sys c1.time c1.machines outs c1.world).2) then
    some (fill { c1 with world := (settleOut sys c1.time c1.machines outs c1.world).1 }
      (settleOut sys c1.time c1.machines outs c1.world).2 ds)
  else none

/-- The world's step for entry `e` from `c` with world draws `ds`: `none` when the draws do not
fit the holes. -/
def worldFill (sys : Sys) (c : Cfg) (e : Entry) (ds : List Nat) : Option (Except Err Cfg) :=
  if DrawsFit ds (holesOf (worldStep sys (c.popW e) e).2) then
    some (fill { c.popW e with world := (worldStep sys (c.popW e) e).1 } (worldStep sys (c.popW e) e).2 ds)
  else none

@[simp] theorem settle_resolve (sys : Sys) (ds : List Nat) : settle (sys.resolve ds) = settle sys := rfl
@[simp] theorem settleOut_resolve (sys : Sys) (ds : List Nat) : settleOut (sys.resolve ds) = settleOut sys := rfl

/-- A system without resources settles nothing. -/
theorem settle_nil_res {sys : Sys} (h : sys.resources = []) (now : Nat) (ops : List (Nat × WOp))
    (touched : List Nat) (w : World) : settle sys now ops touched w = (w, []) := by
  unfold settle; rw [h]; rfl

/-- A system without resources or links has no world steps of its own. -/
theorem worldStepR_nil_res {sys : Sys} (h : sys.resources = []) (hl : sys.links = []) (c0 : Cfg) (e : Entry) :
    worldStepR sys c0 e = (c0.world, []) := by
  unfold worldStepR
  split
  · split <;> simp_all
  · split <;> simp_all
  · split
    · rfl
    · simp [edgeOk_nil_res h]
  · simp [hl]
  · rfl

/-- A system without resources or links has no world steps but its instance operations. -/
theorem worldStep_nil_res {sys : Sys} (h : sys.resources = []) (hl : sys.links = []) (c0 : Cfg) (e : Entry) :
    worldStep sys c0 e = (c0.world, sys.instActs e) := by
  simp only [worldStep, worldStepR_nil_res h hl, List.nil_append]

/-- Without links, the emits and sends of a step are its emits, inserted in order. -/
theorem outActs_nil_links (now : Nat) (ms : List MState) :
    (outs : List Entry) → (w : World) → (acts : List Act) →
    outActs [] now ms outs w acts = (w, acts ++ (outs.filter Entry.isEvent).map Act.put)
  | [], w, acts => by simp [outActs]
  | x :: xs, w, acts => by
    simp only [outActs]
    split
    · rename_i hk
      rw [outActs_nil_links now ms xs w _]
      simp [List.filter_cons, Entry.isEvent, hk]
    · rename_i hk
      simp only [List.getElem?_nil]
      rw [outActs_nil_links now ms xs w _]
      simp [List.filter_cons, Entry.isEvent, hk]
    · rename_i hk1 hk2
      rw [outActs_nil_links now ms xs w _]
      have : (x.kind == EKind.event) = false := by
        cases h : x.kind <;> simp_all
      simp [List.filter_cons, Entry.isEvent, this]

/-- Without resources or links, settling a delivery inserts its emits, in order. -/
theorem settleOut_nil {sys : Sys} (h : sys.resources = []) (hl : sys.links = []) (now : Nat)
    (ms : List MState) (outs : List Entry) (w : World) :
    settleOut sys now ms outs w = (w, (outs.filter Entry.isEvent).map Act.put) := by
  unfold settleOut
  rw [hl, outActs_nil_links, settle_nil_res h]
  simp

/-- Insertions take no draws. -/
theorem holesOf_puts : (l : List Entry) → holesOf (l.map Act.put) = []
  | [] => rfl
  | _ :: xs => by simpa [holesOf] using holesOf_puts xs

/-- Filling with insertions only inserts, in order. -/
theorem fill_puts (ds : List Nat) : (c : Cfg) → (l : List Entry) →
    fill c (l.map Act.put) ds = .ok { c with pending := l.foldl insertByTime c.pending }
  | c, [] => by simp [fill]
  | c, x :: xs => by
    simp only [List.map_cons, fill]
    rw [fill_puts ds (c.enq x) xs]
    rfl
@[simp] theorem worldStep_resolve (sys : Sys) (ds : List Nat) : worldStep (sys.resolve ds) = worldStep sys := rfl

/-- Without resources, a committed delivery settles nothing: no world draws, and the configuration
after settling is the commit. -/
theorem nores_settle {sys : Sys} (hres : sys.resources = []) (hl : sys.links = []) {c1 c2 : Cfg} {w : World}
    {acts : List Act} {wds : List Nat} {outs : List Entry}
    (hs : settleOut sys c1.time c1.machines outs c1.world = (w, acts)) (hfit : DrawsFit wds (holesOf acts))
    (hfill : fill { c1 with world := w } acts wds = .ok c2) :
    wds = [] ∧ c2 = c1.putAll outs := by
  rw [settleOut_nil hres hl] at hs
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rw [holesOf_puts] at hfit
  refine ⟨List.length_eq_zero_iff.mp hfit.1, ?_⟩
  rw [fill_puts] at hfill
  cases hfill; rfl

theorem nores_settle_err {sys : Sys} (hres : sys.resources = []) (hl : sys.links = []) {c1 : Cfg} {w : World}
    {acts : List Act} {wds : List Nat} {outs : List Entry} {err : Err}
    (hs : settleOut sys c1.time c1.machines outs c1.world = (w, acts))
    (hfill : fill { c1 with world := w } acts wds = .error err) : False := by
  rw [settleOut_nil hres hl] at hs
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rw [fill_puts] at hfill
  cases hfill

theorem holesOf_instActs (sys : Sys) (e : Entry) : holesOf (sys.instActs e) = [] := by
  unfold Sys.instActs
  repeat' split
  all_goals rfl

/-- Without resources or links, a world entry takes its instance operations, with no draws. -/
theorem nores_world {sys : Sys} (hres : sys.resources = []) (hl : sys.links = []) {c0 c2 : Cfg} {e : Entry}
    {w : World} {acts : List Act} {wds : List Nat} (hs : worldStep sys c0 e = (w, acts))
    (hfit : DrawsFit wds (holesOf acts)) (hfill : fill { c0 with world := w } acts wds = .ok c2) :
    wds = [] ∧ fill c0 (sys.instActs e) [] = .ok c2 := by
  rw [worldStep_nil_res hres hl] at hs
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rw [holesOf_instActs] at hfit
  have hw : wds = [] := List.length_eq_zero_iff.mp hfit.1
  subst hw
  exact ⟨rfl, hfill⟩

theorem nores_world_err {sys : Sys} (hres : sys.resources = []) (hl : sys.links = []) {c0 : Cfg} {e : Entry}
    {w : World} {acts : List Act} {wds : List Nat} {err : Err} (hs : worldStep sys c0 e = (w, acts))
    (hfit : DrawsFit wds (holesOf acts)) (hfill : fill { c0 with world := w } acts wds = .error err) :
    wds = [] ∧ fill c0 (sys.instActs e) [] = .error err := by
  rw [worldStep_nil_res hres hl] at hs
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rw [holesOf_instActs] at hfit
  have hw : wds = [] := List.length_eq_zero_iff.mp hfit.1
  subst hw
  exact ⟨rfl, hfill⟩

theorem drawsFit_nil {wds : List Nat} (h : wds = []) : DrawsFit wds (holesOf []) := by
  subst h; exact ⟨rfl, by simp⟩

/-- The world `w'` is `w` up to its link queues. -/
def World.SameRes (w w' : World) : Prop := w'.res = w.res ∧ w'.nextReq = w.nextReq ∧ w'.active = w.active

theorem World.SameRes.refl (w : World) : w.SameRes w := ⟨rfl, rfl, rfl⟩

theorem World.SameRes.trans {w w1 w2 : World} (h1 : w.SameRes w1) (h2 : w1.SameRes w2) : w.SameRes w2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem World.setLq_sameRes (w : World) (l : Nat) (k : Option Nat) (q : LQ) : w.SameRes (w.setLq l k q) := by
  unfold World.setLq; split <;> exact ⟨rfl, rfl, rfl⟩

/-- An operation on an instance keeps everything but the machines (their number kept) and the
pending list. -/
def Cfg.SameCore (c c' : Cfg) : Prop :=
  c'.time = c.time ∧ c'.attempts = c.attempts ∧ c'.attCap = c.attCap ∧ c'.world = c.world ∧
    c'.counters = c.counters ∧ c'.machines.length = c.machines.length

theorem Cfg.SameCore.refl (c : Cfg) : c.SameCore c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Cfg.SameCore.trans {a b c : Cfg} (h1 : a.SameCore b) (h2 : b.SameCore c) : a.SameCore c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

theorem crashOne_core {c c' : Cfg} {fi m : Nat} {r : Option Nat} {b : Bool}
    (h : c.crashOne fi m r = .ok (c', b)) : c.SameCore c' := by
  unfold Cfg.crashOne at h
  split at h
  · split at h
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp⟩
      · split at h
        · cases h
        · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [Cfg.enq]⟩
    · cases h; exact Cfg.SameCore.refl _
  · cases h; exact Cfg.SameCore.refl _

theorem crashOne_err {c : Cfg} {fi m : Nat} {r : Option Nat} {err : Err}
    (h : c.crashOne fi m r = .error err) : err = .timeBound := by
  unfold Cfg.crashOne at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h; rfl
        · cases h
    · cases h
  · cases h

theorem crashAll_core {fi : Nat} {r : Option Nat} : (ms : List Nat) → {c c' : Cfg} → {any b : Bool} →
    c.crashAll fi r ms any = .ok (c', b) → c.SameCore c'
  | [], c, c', any, b, h => by
    simp only [Cfg.crashAll, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact Cfg.SameCore.refl _
  | m :: ms, c, c', any, b, h => by
    simp only [Cfg.crashAll] at h
    split at h
    · cases h
    · rename_i c1 b1 h1
      exact (crashOne_core h1).trans (crashAll_core ms h)

theorem crashAll_err {fi : Nat} {r : Option Nat} : (ms : List Nat) → {c : Cfg} → {any : Bool} → {err : Err} →
    c.crashAll fi r ms any = .error err → err = .timeBound
  | [], c, any, err, h => by simp [Cfg.crashAll] at h
  | m :: ms, c, any, err, h => by
    simp only [Cfg.crashAll] at h
    split at h
    · rename_i e1 h1; cases h; exact crashOne_err h1
    · exact crashAll_err ms h

theorem instOp_core {c c' : Cfg} {o : IOp} (h : c.instOp o = .ok c') : c.SameCore c' := by
  unfold Cfg.instOp at h
  split at h
  · split at h
    · cases h
    · rename_i c1 any h1
      have hc := crashAll_core _ h1
      split at h
      · split at h
        · cases h; exact hc.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases h; exact hc
      · cases h; exact hc
  · split at h
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp⟩
      · cases h; exact Cfg.SameCore.refl _
    · cases h; exact Cfg.SameCore.refl _

theorem instOp_err {c : Cfg} {o : IOp} {err : Err} (h : c.instOp o = .error err) : err = .timeBound := by
  unfold Cfg.instOp at h
  split at h
  · split at h
    · rename_i e1 h1; cases h; exact crashAll_err _ h1
    · split at h
      · split at h <;> cases h
      · cases h
  · split at h
    · split at h <;> cases h
    · cases h

/-- An operation on an instance (the only act that changes a machine). -/
def Act.isInst : Act → Bool
  | .inst _ => true
  | _ => false

/-- Filling keeps the number of machines, the time, the attempt counts and the world up to its
link queues. -/
theorem fill_frameW : {c c' : Cfg} → {acts : List Act} → {ds : List Nat} → fill c acts ds = .ok c' →
    c'.machines.length = c.machines.length ∧ c'.time = c.time ∧ c'.attempts = c.attempts ∧
      c'.attCap = c.attCap ∧ c.world.SameRes c'.world
  | c, c', [], ds, h => by simp only [fill] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, World.SameRes.refl _⟩
  | c, c', .inst o :: as, ds, h => by
    simp only [fill] at h
    split at h
    · cases h
    · rename_i c1 h1
      obtain ⟨a1, a2, a3, a4, a5⟩ := fill_frameW h
      obtain ⟨b1, b2, b3, b4, -, b6⟩ := instOp_core h1
      refine ⟨a1.trans b6, a2.trans b1, a3.trans b2, a4.trans b3, ?_⟩
      rw [b4] at a5; exact a5
  | c, c', .put e :: as, ds, h => by
    simp only [fill] at h
    have h' := fill_frameW h
    exact h'
  | c, c', .prop l k ord _ m :: as, ds, h => by
    simp only [fill] at h
    split at h
    · cases h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := fill_frameW h
      refine ⟨h1, h2, h3, h4, World.SameRes.trans ?_ h5⟩
      unfold Cfg.propagate
      split
      · exact World.setLq_sameRes _ _ _ _
      · exact World.SameRes.refl _
  | c, c', .ins _ _ _ e :: as, ds, h => by
    simp only [fill] at h
    have h' := fill_frameW h
    exact h'
  | c, c', .hole ri r dm waited num den :: as, ds, h => by
    simp only [fill] at h
    split at h
    · cases h
    · split at h
      · cases h
      · have h' := fill_frameW h
        exact h'
  | c, c', .rm ri rid :: as, ds, h => by
    simp only [fill] at h
    have h' := fill_frameW h
    exact h'
  | c, c', .note _ :: as, ds, h => by
    simp only [fill] at h
    have h' := fill_frameW h
    exact h'
  | c, c', .fail _ :: as, ds, h => by simp only [fill] at h; cases h

/-- The machines an act changes: those an operation on an instance names. -/
def Act.touches (j : Nat) : Act → Bool
  | .inst (.crash _ ms _ _) => ms.contains j
  | .inst (.restart m _ _) => m == j
  | _ => false

theorem crashOne_untouched {c c' : Cfg} {fi m : Nat} {r : Option Nat} {b : Bool}
    (h : c.crashOne fi m r = .ok (c', b)) (j : Nat) (hj : j ≠ m) : c'.machines[j]? = c.machines[j]? := by
  unfold Cfg.crashOne at h
  split at h
  · split at h
    · split at h
      · cases h; exact List.getElem?_set_ne (Ne.symm hj)
      · split at h
        · cases h
        · cases h; exact List.getElem?_set_ne (Ne.symm hj)
    · cases h; rfl
  · cases h; rfl

theorem crashAll_untouched {fi : Nat} {r : Option Nat} : (ms : List Nat) → {c c' : Cfg} → {any b : Bool} →
    c.crashAll fi r ms any = .ok (c', b) → ∀ j, ms.contains j = false → c'.machines[j]? = c.machines[j]?
  | [], c, c', any, b, h, j, _ => by
    simp only [Cfg.crashAll, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | m :: ms, c, c', any, b, h, j, hj => by
    simp only [Cfg.crashAll] at h
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hj
    split at h
    · cases h
    · rename_i c1 b1 h1
      rw [crashAll_untouched ms h j hj.2, crashOne_untouched h1 j hj.1]

theorem instOp_untouched {c c' : Cfg} {o : IOp} (h : c.instOp o = .ok c') (j : Nat)
    (hj : (Act.inst o).touches j = false) : c'.machines[j]? = c.machines[j]? := by
  cases o with
  | crash fi ms r n =>
    simp only [Act.touches] at hj
    simp only [Cfg.instOp] at h
    split at h
    · cases h
    · rename_i c1 any h1
      have hu := crashAll_untouched ms h1 j hj
      split at h
      · split at h
        · cases h; exact hu
        · cases h; exact hu
      · cases h; exact hu
  | restart m k x =>
    simp only [Act.touches, beq_eq_false_iff_ne] at hj
    simp only [Cfg.instOp] at h
    split at h
    · split at h
      · cases h; exact List.getElem?_set_ne hj
      · cases h; rfl
    · cases h; rfl

theorem fill_untouched : {c c' : Cfg} → {acts : List Act} → {ds : List Nat} → fill c acts ds = .ok c' →
    ∀ j, (∀ a ∈ acts, a.touches j = false) → c'.machines[j]? = c.machines[j]?
  | c, c', [], ds, h, j, _ => by simp only [fill] at h; cases h; rfl
  | c, c', .inst o :: as, ds, h, j, hj => by
    simp only [fill] at h
    split at h
    · cases h
    · rename_i c1 h1
      rw [fill_untouched h j (fun a h' => hj a (List.mem_cons_of_mem _ h')),
        instOp_untouched h1 j (hj _ List.mem_cons_self)]
  | c, c', .put e :: as, ds, h, j, hj => by
    simp only [fill] at h
    have := fill_untouched h j (fun a h' => hj a (List.mem_cons_of_mem _ h'))
    exact this
  | c, c', .prop l k ord _ m :: as, ds, h, j, hj => by
    simp only [fill] at h
    split at h
    · cases h
    · have := fill_untouched h j (fun a h' => hj a (List.mem_cons_of_mem _ h'))
      rw [this]; unfold Cfg.propagate; split <;> rfl
  | c, c', .ins _ _ _ e :: as, ds, h, j, hj => by
    simp only [fill] at h
    have := fill_untouched h j (fun a h' => hj a (List.mem_cons_of_mem _ h'))
    exact this
  | c, c', .hole ri r dm waited num den :: as, ds, h, j, hj => by
    simp only [fill] at h
    split at h
    · cases h
    · split at h
      · cases h
      · have := fill_untouched h j (fun a h' => hj a (List.mem_cons_of_mem _ h'))
        exact this
  | c, c', .rm ri rid :: as, ds, h, j, hj => by
    simp only [fill] at h
    have := fill_untouched h j (fun a h' => hj a (List.mem_cons_of_mem _ h'))
    exact this
  | c, c', .note _ :: as, ds, h, j, hj => by
    simp only [fill] at h
    have := fill_untouched h j (fun a h' => hj a (List.mem_cons_of_mem _ h'))
    exact this
  | c, c', .fail _ :: as, ds, h, j, hj => by simp only [fill] at h; cases h

theorem touches_of_noInst {a : Act} (h : a.isInst = false) (j : Nat) : a.touches j = false := by
  cases a <;> simp_all [Act.isInst, Act.touches]

/-- Filling without operations on instances keeps the machines, the time, the attempt counts and
the world up to its link queues (the last delivery of an ordered link): it inserts and removes
pending entries. -/
theorem fill_frame : {c c' : Cfg} → {acts : List Act} → {ds : List Nat} → (∀ a ∈ acts, a.isInst = false) →
    fill c acts ds = .ok c' →
    c'.machines = c.machines ∧ c'.time = c.time ∧ c'.attempts = c.attempts ∧ c'.attCap = c.attCap ∧
      c.world.SameRes c'.world
  | c, c', [], ds, _, h => by simp only [fill] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, World.SameRes.refl _⟩
  | c, c', .inst o :: as, ds, hn, h => by simp [Act.isInst] at hn
  | c, c', .put e :: as, ds, hn, h => by
    simp only [fill] at h
    have h' := fill_frame (fun a h' => hn a (List.mem_cons_of_mem _ h')) h
    exact h'
  | c, c', .prop l k ord _ m :: as, ds, hn, h => by
    simp only [fill] at h
    split at h
    · cases h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := fill_frame (fun a h' => hn a (List.mem_cons_of_mem _ h')) h
      refine ⟨h1, h2, h3, h4, World.SameRes.trans ?_ h5⟩
      unfold Cfg.propagate
      split
      · exact World.setLq_sameRes _ _ _ _
      · exact World.SameRes.refl _
  | c, c', .ins _ _ _ e :: as, ds, hn, h => by
    simp only [fill] at h
    have h' := fill_frame (fun a h' => hn a (List.mem_cons_of_mem _ h')) h
    exact h'
  | c, c', .hole ri r dm waited num den :: as, ds, hn, h => by
    simp only [fill] at h
    split at h
    · cases h
    · split at h
      · cases h
      · have h' := fill_frame (fun a h' => hn a (List.mem_cons_of_mem _ h')) h
        exact h'
  | c, c', .rm ri rid :: as, ds, hn, h => by
    simp only [fill] at h
    have h' := fill_frame (fun a h' => hn a (List.mem_cons_of_mem _ h')) h
    exact h'
  | c, c', .note _ :: as, ds, hn, h => by
    simp only [fill] at h
    have h' := fill_frame (fun a h' => hn a (List.mem_cons_of_mem _ h')) h
    exact h'
  | c, c', .fail _ :: as, ds, _, h => by simp only [fill] at h; cases h

/-- A copy of entry `e`, `by_` later, marked as done by fault `i`; `timeBound` at or beyond
`2^53`. -/
def later (e : Entry) (i by_ : Nat) : Except Err Entry :=
  if timeLimit ≤ e.time + by_ then .error .timeBound
  else .ok { e with time := e.time + by_, done := e.done ++ [i] }

/-- After a delivery that committed, the first active `duplicate` fault that acts on the attempt
and has not acted on this entry queues a copy (`duplicateAfter`, Format2.lean:2122-2140). -/
def duplicate (act : List (Nat × Fault)) (e : Entry) (att : Nat) : Except Err Cfg → Except Err Cfg
  | .error err => .error err
  | .ok c' =>
    match act.find? (fun p => p.2.hits [.duplicate] e.event att e.time && !(e.done.contains p.1)) with
    | none => .ok c'
    | some (i, f) => match later e i f.by_ with
      | .error err => .error err
      | .ok cp => .ok (c'.enq cp)

/-! ### Routes (WG-5683)

When an event entry that has no target and whose routes are not decided yet is delivered, the
routes of its event are decided first, in `Sys.routes` order, before the faults act on the attempt
(format 2's `decideRoutes`, Format2.lean:1770-1830 and 2283-2291): each picks one instance of its
behaviour, a keyed route creating the instance in the group's next free slot, a round-robin route
advancing its counter, a random route taking one draw of the step (the first of its world draws).
The entry then carries the routes, and a delayed or duplicated copy keeps them. -/

/-- The units machine `m` holds plus its requests waiting, on resource state `s` (format 2's load
of an instance for a least-busy route). -/
def loadOf (m : Nat) (s : RSt) : Nat :=
  Res.sumUnits (fun h => h.owner == m) s.holds + (s.waiting.filter (·.owner == m)).length

/-- The first machine of least load (format 2 keeps the earlier one on a tie). -/
def leastOf (ld : Nat → Nat) : List Nat → Option Nat → Option Nat
  | [], acc => acc
  | m :: ms, none => leastOf ld ms (some m)
  | m :: ms, some u => leastOf ld ms (some (if ld m < ld u then m else u))

/-- What a route decision reads and writes: the machines (liveness and keys) and the counters; it
also reads the world. -/
abbrev RSt' := List MState × List Nat

/-- A route decision takes a draw: a random route whose behaviour has an instance. -/
def routeDraws (r : Route) (st : RSt') : Bool :=
  match r.by_ with
  | .random => !(instsOf st.1 r.group).isEmpty
  | _ => false

/-- The decision of route `i` for entry `e` from machines and counters `st` (reading the world
`w`) when it takes no draw: the machines and counters after it (a keyed instance created, a counter
advanced) and the machine picked (`none`: the behaviour has no instance). -/
def routeDet (i : Nat) (r : Route) (e : Entry) (w : World) (st : RSt') : Except Err (RSt' × Option Nat) :=
  let ms := st.1
  let cs := st.2
  let insts := instsOf ms r.group
  match r.by_ with
  | .keyed f =>
    match lookupField f e.payload with
    | none => .error (.routeField i)
    | some v =>
      match insts.find? (fun m => (ms[m]?.bind (·.key)) == some v) with
      | some m => .ok (st, some m)
      | none =>
        match r.group.findSome? (fun m => match ms[m]? with
            | some x => if x.live then none else some (m, x)
            | none => none) with
        | none => .error (.routeFull i)
        | some (m, x) => .ok ((ms.set m { x with live := true, key := some v }, cs), some m)
  | .key f h =>
    match lookupField f e.payload with
    | none => .error (.routeField i)
    | some v => .ok (st, insts[h v % insts.length]?)
  | .roundRobin =>
    match insts with
    | [] => .ok (st, none)
    | _ =>
      let n := cs.getD i 0
      .ok ((ms, setAt cs i ((n + 1) % insts.length)), insts[n % insts.length]?)
  | .leastBusy res =>
    let ld := fun m => match res.bind (fun ri => w.res[ri]?) with
      | some s => loadOf m s
      | none => 0
    .ok (st, leastOf ld insts none)
  | .random => .ok (st, none)

/-- The decision of route `i` for entry `e`, with the step's draws left `ds`: the machines and
counters after it, the machine picked and the draws left. A random route whose behaviour has
instances takes the next draw, the position of the instance; `none`: no draw left, or one past the
instances. -/
def routeOne (i : Nat) (r : Route) (e : Entry) (w : World) (st : RSt') (ds : List Nat) :
    Option (Except Err (RSt' × Option Nat × List Nat)) :=
  if routeDraws r st then
    match ds with
    | d :: rest =>
      if d < (instsOf st.1 r.group).length then some (.ok (st, (instsOf st.1 r.group)[d]?, rest)) else none
    | [] => none
  else some ((routeDet i r e w st).map (fun x => (x.1, x.2, ds)))

/-- The decisions of the routes `rs` (with their indices), in order, stopping at the first that
fails (with the draws left then). -/
def routesFrom (e : Entry) (w : World) : List (Nat × Route) → RSt' → List (List Nat × Nat) → List Nat →
    Option (Except (Err × List Nat) (RSt' × List (List Nat × Nat) × List Nat))
  | [], st, acc, ds => some (.ok (st, acc, ds))
  | (i, r) :: rest, st, acc, ds =>
    match routeOne i r e w st ds with
    | none => none
    | some (.error err) => some (.error (err, ds))
    | some (.ok (st', pick, ds')) => routesFrom e w rest st' (acc ++ (pick.map (fun m => (r.group, m))).toList) ds'

/-- The routes of event `ev`, with their indices, in order. -/
def Sys.routesOf (sys : Sys) (ev : Nat) : List (Nat × Route) :=
  ((List.range sys.routes.length).zip sys.routes).filter (fun p => p.2.event == ev)

/-- An entry whose routes are decided when it is delivered: an event entry with no target, its
routes not decided yet, and its event has routes. -/
def Sys.toRoute (sys : Sys) (e : Entry) : Bool :=
  e.kind == .event && e.routes.isNone && e.target.isNone && !(sys.routesOf e.event).isEmpty

/-- Deciding the routes of entry `e` delivered from `c` with world draws `ds`: the configuration
after the decisions, the entry with its routes, and the draws left; `c`, `e` and `ds` themselves
when no route is decided. -/
def routeOf (sys : Sys) (c : Cfg) (e : Entry) (ds : List Nat) :
    Option (Except (Err × List Nat) (Cfg × Entry × List Nat)) :=
  if sys.toRoute e then
    match routesFrom e c.world (sys.routesOf e.event) (c.machines, c.counters) [] ds with
    | none => none
    | some (.error x) => some (.error x)
    | some (.ok (st, rs, rest)) =>
      some (.ok ({ c with machines := st.1, counters := st.2 }, { e with routes := some rs }, rest))
  else some (.ok (c, e, ds))

/-- The draw site of random route `i` (a site no transition has, so that the run's book can name
its stream, format 2's `route:{event}:{behavior}`). -/
def routeSite (i : Nat) : Nat × Nat × Nat := (i, 0, 4294967296)

/-- The draws the decisions of routes `rs` take: one per random route whose behaviour has an
instance, each one of the instances' positions, up to the first decision that fails. -/
def routeHolesFrom (e : Entry) (w : World) : List (Nat × Route) → RSt' → List ((Nat × Nat × Nat) × Dist)
  | [], _ => []
  | (i, r) :: rest, st =>
    if routeDraws r st then
      (routeSite i, Dist.choice (List.range (instsOf st.1 r.group).length)) :: routeHolesFrom e w rest st
    else match routeDet i r e w st with
      | .ok (st', _) => routeHolesFrom e w rest st'
      | .error _ => []

/-- The draws deciding the routes of entry `e` delivered from `c` takes: the first draws of the
step's world draws. -/
def routeHoles (sys : Sys) (c : Cfg) (e : Entry) : List ((Nat × Nat × Nat) × Dist) :=
  if sys.toRoute e then routeHolesFrom e c.world (sys.routesOf e.event) (c.machines, c.counters) else []

/-- The number of draws deciding the routes of `e` from `c` takes. -/
def Sys.nR (sys : Sys) (c : Cfg) (e : Entry) : Nat := (routeHoles sys c e).length

/-- `c` with the entry `e` at index `k` taken, and the parts of it that pauses defer queued. -/
def Cfg.popP (c : Cfg) (act : List (Nat × Fault)) (n k : Nat) (e : Entry) : Cfg :=
  (c.pop k e).putAll (pauseCopies act c.machines n e)

/-- The delivery of an event entry `e` taken from index `k` of `c`, under the active faults `act`,
with phase 2 given by `p2` and world draws `wds`. The attempt count of its event is advanced; an
active `drop`/`lose` fault acting on the attempt drops it; otherwise the first active
`delay`/`retry` fault acting on it that has not delayed it yet re-queues it later; otherwise it is
delivered (phase 1 on the snapshot, phase 2, the commit, the settling of the world), and then a
`duplicate` fault may queue a copy. A step that does not settle takes no world draws. -/
def deliverEvent (sys : Sys)
    (p2 : Cfg → Entry → List (Winner sys) → List MState → Except Err (List MState × Emitted))
    (act : List (Nat × Fault)) (c : Cfg) (k : Nat) (e : Entry) (wds : List Nat) :
    Option (Except Err Cfg) :=
  let att := c.attemptsOf e.event + 1
  if act.any (fun p => p.2.hits [.drop, .lose] e.event att e.time) then
    if wds = [] then some (.ok (c.pop k e)) else none
  else match act.find? (fun p => p.2.hits [.delay, .retry] e.event att e.time && !(e.done.contains p.1)) with
    | some (i, f) =>
      if wds = [] then some (match later e i f.by_ with
        | .error err => .error err
        | .ok cp => .ok ((c.pop k e).enq cp)) else none
    | none => match winners sys act (c.popP act sys.sig.machines k e) e with
      | .error err => if wds = [] then some (.error err) else none
      | .ok ws => match p2 (c.popP act sys.sig.machines k e) e ws c.machines with
        | .error err => if wds = [] then some (.error err) else none
        | .ok (ms, bs) =>
          (settleFill sys ((c.popP act sys.sig.machines k e).commit sys.sig.machines ms bs) (inMachineOrder sys.sig.machines bs) wds).map
            (duplicate act e att)

/-- The delivery of the pending entry at index `k` under fault mask `mask`, with phase 2 given by
`p2` and world draws `wds` (format 2's `stepHead`, Format2.lean:2195-2330, in calculus terms). The
entry must have minimal time and not be after `stopAt`. An event entry is delivered by
`deliverEvent`; an entry of the world takes the world's step (`worldFill`). -/
def deliverWith (sys : Sys)
    (p2 : Cfg → Entry → List (Winner sys) → List MState → Except Err (List MState × Emitted))
    (mask : List Bool) (c : Cfg) (k : Nat) (wds : List Nat) : Option (Except Err Cfg) :=
  match c.pending[k]? with
  | none => none
  | some e =>
    if c.pending.all (fun x => decide (e.time ≤ x.time)) && sys.stopAt.all (fun s => decide (e.time ≤ s)) then
      match e.kind with
      | .event => match routeOf sys c e (wds.take (sys.nR c e)) with
        | none => none
        | some (.error (err, rest)) => if rest = [] ∧ wds.drop (sys.nR c e) = [] then some (.error err) else none
        | some (.ok (c1, e1, rest)) =>
          if rest = [] then deliverEvent sys p2 (sys.active mask) c1 k e1 (wds.drop (sys.nR c e)) else none
      | _ => worldFill sys c e wds
    else none

/-- Delivers the pending entry at index `k` under fault mask `mask`. `none`: no step has this
label (`k` is not the index of an entry of minimal time, or the entry is after `stopAt`).
`some (.error _)`: the step fails. Guards read the configuration at the start of the step, with
the time advanced to the entry's; the winners fire under snapshot reads (`phase2`). -/
def deliverAt (sys : Sys) (mask : List Bool) (c : Cfg) (k : Nat) (wds : List Nat) :
    Option (Except Err Cfg) :=
  deliverWith sys (phase2 sys) mask c k wds

/-- For contrast, the same delivery under the next-configuration reads of `phase2Next`. -/
def deliverNext (sys : Sys) (mask : List Bool) (c : Cfg) (k : Nat) (wds : List Nat) :
    Option (Except Err Cfg) :=
  deliverWith sys (phase2Next sys) mask c k wds

/-- The state a delivery leads to from `c`: the new configuration, or the error state carrying
`c`. -/
def outcome (mask : List Bool) (c : Cfg) : Except Err Cfg → State
  | .ok c' => .run mask c'
  | .error _ => .err mask c

/-- Adds the entry of an `inject` fault to a queue; other faults add nothing. -/
def injectStep (q : List Entry) (p : Nat × Fault) : List Entry :=
  if p.2.kind = .inject then insertByTime q { time := p.2.at_, event := p.2.event, payload := p.2.payload }
  else q

/-- The entry of an edge of the window of resource fault `fi`. -/
def edgeEntry (fi t : Nat) (on : Bool) : Entry :=
  { time := t, event := 0, payload := [], kind := .faultEdge fi on }

/-- Adds the edges of a windowed resource fault on a resource of the system to a queue: the start
of its window, then its end if it has one; other faults add nothing. -/
def Sys.edgeStep (sys : Sys) (q : List Entry) (p : Nat × Fault) : List Entry :=
  if sys.edgeOk p.2 then
    match p.2.window with
    | some (a, some u) => insertByTime (insertByTime q (edgeEntry p.1 a true)) (edgeEntry p.1 u false)
    | some (a, none) => insertByTime q (edgeEntry p.1 a true)
    | none => q
  else if p.2.kind == .crash then insertByTime q (edgeEntry p.1 p.2.at_ true)
  else q

/-- An untimed resource fault on a resource of the system acts from the start; a `set-capacity`
among them sets the resource's capacity (the last one decides, format 2's `effCapacity faults []`,
Format2.lean:2414). Other faults leave the world as it is. -/
def Sys.initWorldStep (sys : Sys) (w : World) (p : Nat × Fault) : World :=
  if sys.edgeOk p.2 && p.2.window.isNone then
    let w := { w with active := w.active ++ [p.1] }
    if p.2.kind == .setCapacity then
      match w.res[p.2.res]? with
      | some s => { w with res := w.res.set p.2.res { s with capacity := p.2.capacity } }
      | none => w
    else w
  else w

/-- The initial configuration under `mask`: the scenario's entries, then the entries of the
active `inject` faults, then the edges of the active windowed resource faults, in fault order
(`initialConf`, Format2.lean:2374-2407); the untimed resource faults of the mask act from the
start. -/
def Sys.initCfg (sys : Sys) (mask : List Bool) : Cfg :=
  { sys.init with pending := (sys.active mask).foldl sys.edgeStep ((sys.active mask).foldl injectStep sys.init.pending),
                  world := (sys.active mask).foldl sys.initWorldStep sys.init.world }

@[simp] theorem resolve_active (sys : Sys) (ds : List Nat) (mask : List Bool) :
    (sys.resolve ds).active mask = sys.active mask := rfl
@[simp] theorem resolve_stopAt (sys : Sys) (ds : List Nat) : (sys.resolve ds).stopAt = sys.stopAt := rfl
@[simp] theorem resolve_sig (sys : Sys) (ds : List Nat) : (sys.resolve ds).sig = sys.sig := rfl
@[simp] theorem resolve_init (sys : Sys) (ds : List Nat) : (sys.resolve ds).init = sys.init := rfl
@[simp] theorem resolve_faults (sys : Sys) (ds : List Nat) : (sys.resolve ds).faults = sys.faults := rfl
theorem resolve_nil {sys : Sys} (h : sys.samples = []) (ds : List Nat) : sys.resolve ds = sys := by
  obtain ⟨sig, tr, init, fa, st, sa, rs⟩ := sys
  simp only at h
  subst h
  have key : ∀ (m : Fin sig.machines) (l : List (Exegra.Core.Behav.Trans sig m)),
      l.mapIdx (fun i t => { t with effects := t.effects.mapIdx (fun j (eff : Effect sig m) =>
          match (Sys.siteDraw { sig := sig, trans := tr, init := init, faults := fa, stopAt := st, samples := [], resources := rs } ds m.val i j) with
          | some a => eff.withAfter a
          | none => eff) }) = l := by
    intro m l
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_mapIdx, Sys.siteDraw, List.findIdx?_nil, Option.bind_none]
      cases l[i] with
      | mk a b c d e f =>
        simp only [Trans.mk.injEq, true_and, and_true]
        apply List.ext_getElem
        · simp
        · intro j _ _; simp
  simp only [Sys.resolve]
  congr 1
  funext m
  exact key m (tr m)

/-! ### Labels and the declarative step relation -/

/-- A label of a step: the delivered entry, identified by itself (so by something that does not
change when other entries are inserted or removed), and the draws of the step, one per sampled
delay of the system (`Sys.samples`), in order. -/
structure Label where
  entry : Entry
  draws : List Nat := []
  /-- The world draws of the step: one per hole of its settling (`holesOf`), in order. -/
  wdraws : List Nat := []
  deriving DecidableEq, Repr

/-- The draws are one per sampled delay, each in the support of its distribution. -/
def DrawsOk (sys : Sys) (ds : List Nat) : Prop :=
  ds.length = sys.dists.length ∧ ∀ p ∈ ds.zip sys.dists, p.1 ∈ p.2.support

instance (sys : Sys) (ds : List Nat) : Decidable (DrawsOk sys ds) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The entry `e` may be delivered from `c`: it is pending, of minimal time, and not after
`stopAt`. -/
def Ready (sys : Sys) (c : Cfg) (e : Entry) : Prop :=
  e ∈ c.pending ∧ (∀ x ∈ c.pending, e.time ≤ x.time) ∧ ∀ s ∈ sys.stopAt, e.time ≤ s

/-- `c` with the entry `e` taken for delivery: the time advanced to the entry's, its first
occurrence removed, the attempt count of its event advanced. -/
def Cfg.popE (c : Cfg) (e : Entry) : Cfg :=
  { c with time := e.time, pending := c.pending.erase e,
           attempts := c.bumpAttempts e.event }

/-- `c` with the entry `e` taken for delivery, and the parts of its routed form `e1` that pauses
defer queued. -/
def Cfg.popEP (c : Cfg) (act : List (Nat × Fault)) (n : Nat) (e e1 : Entry) : Cfg :=
  (c.popE e).putAll (pauseCopies act c.machines n e1)

/-- The first active `duplicate` fault that acts on attempt `att` of `e` and has not acted on it
yet, if any. -/
def dupFault (act : List (Nat × Fault)) (e : Entry) (att : Nat) : Option (Nat × Fault) :=
  act.find? (fun p => p.2.hits [.duplicate] e.event att e.time && !(e.done.contains p.1))

/-- The first active `delay` or `retry` fault that acts on attempt `att` of `e` and has not
delayed it yet, if any. -/
def delayFault (act : List (Nat × Fault)) (e : Entry) (att : Nat) : Option (Nat × Fault) :=
  act.find? (fun p => p.2.hits [.delay, .retry] e.event att e.time && !(e.done.contains p.1))

/-- A drop fault acts on the attempt. -/
def dropHit (act : List (Nat × Fault)) (e : Entry) (att : Nat) : Prop :=
  act.any (fun p => p.2.hits [.drop, .lose] e.event att e.time) = true

/-- After a committed delivery, the copy the first active `duplicate` fault queues (or none). -/
inductive Dup (act : List (Nat × Fault)) (e : Entry) (att : Nat) (c' : Cfg) : Cfg → Prop
  | none : dupFault act e att = none → Dup act e att c' c'
  | some {i : Nat} {f : Fault} {cp : Entry} : dupFault act e att = some (i, f) →
      later e i f.by_ = .ok cp → Dup act e att c' (c'.enq cp)

/-- A delivery of `e` with world draws `ds` fails: phase 1 or phase 2 fails (and the step takes no
world draws), the settling of the world fails, or the copy a `duplicate` fault queues fails. -/
inductive Fails (sys : Sys) (act : List (Nat × Fault)) (c0 : Cfg) (e : Entry) (att : Nat) (ds : List Nat) : Prop
  | winners {err : Err} : ds = [] → winners sys act c0 e = .error err → Fails sys act c0 e att ds
  | phase2 {ws : List (Winner sys)} {err : Err} : ds = [] → winners sys act c0 e = .ok ws →
      phase2 sys c0 e ws c0.machines = .error err → Fails sys act c0 e att ds
  | settle {ws : List (Winner sys)} {ms : List MState} {bs : Emitted} {w : World} {acts : List Act}
      {err : Err} : winners sys act c0 e = .ok ws → phase2 sys c0 e ws c0.machines = .ok (ms, bs) →
      settleOut sys (c0.commit sys.sig.machines ms bs).time (c0.commit sys.sig.machines ms bs).machines (inMachineOrder sys.sig.machines bs)
        (c0.commit sys.sig.machines ms bs).world = (w, acts) →
      DrawsFit ds (holesOf acts) →
      fill { c0.commit sys.sig.machines ms bs with world := w } acts ds = .error err → Fails sys act c0 e att ds
  | dup {ws : List (Winner sys)} {ms : List MState} {bs : Emitted} {w : World} {acts : List Act}
      {c2 : Cfg} {i : Nat} {f : Fault} {err : Err} : winners sys act c0 e = .ok ws →
      phase2 sys c0 e ws c0.machines = .ok (ms, bs) →
      settleOut sys (c0.commit sys.sig.machines ms bs).time (c0.commit sys.sig.machines ms bs).machines (inMachineOrder sys.sig.machines bs)
        (c0.commit sys.sig.machines ms bs).world = (w, acts) →
      DrawsFit ds (holesOf acts) →
      fill { c0.commit sys.sig.machines ms bs with world := w } acts ds = .ok c2 →
      dupFault act e att = some (i, f) → later e i f.by_ = .error err → Fails sys act c0 e att ds

/-- **The step relation of the calculus**, stated without the executable delivery. A step delivers
the entry `l.entry`, which has minimal time among the pending entries and is not after `stopAt`,
with draws `l.draws` in the supports of the distributions. For an event entry, the faults of the
mask then act on the attempt in the order format 2 gives them, and a delivery commits phase 2's
result and settles the world, with world draws `l.wdraws` that fit the holes of the settling
(`DrawsFit`: one per hole, each in the support of its demand). An entry of the world takes the
world's step (`worldStep`), with world draws that fit its holes (an `op` entry, which is never
pending, would be taken with no effect). Evaluation (phase 1 and phase 2)
is the calculus's own `winners` and `phase2` on the system with the draws substituted. **This is
the boundary of the independence**: `Step` does not mention the executable `deliver`, but guard and
effect evaluation, winner selection, the commit and settling are the functions `deliver` also uses,
so `deliver_iff_step` checks the scheduling, faults, draws and queue handling against a second
statement, not the evaluation. -/
inductive Step (sys : Sys) (mask : List Bool) (c : Cfg) : Label → State → Prop
  | drop {l : Label} {c1 : Cfg} {e1 : Entry} : DrawsOk sys l.draws → Ready sys c l.entry →
      l.entry.kind = .event → routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.ok (c1, e1, [])) → l.wdraws.drop (sys.nR c l.entry) = [] →
      dropHit (sys.active mask) e1 (c1.attemptsOf e1.event + 1) →
      Step sys mask c l (.run mask (c1.popE l.entry))
  | delay {l : Label} {c1 : Cfg} {e1 : Entry} {i : Nat} {f : Fault} {cp : Entry} :
      DrawsOk sys l.draws → Ready sys c l.entry →
      l.entry.kind = .event → routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.ok (c1, e1, [])) → l.wdraws.drop (sys.nR c l.entry) = [] →
      ¬ dropHit (sys.active mask) e1 (c1.attemptsOf e1.event + 1) →
      delayFault (sys.active mask) e1 (c1.attemptsOf e1.event + 1) = some (i, f) →
      later e1 i f.by_ = .ok cp →
      Step sys mask c l (.run mask ((c1.popE l.entry).enq cp))
  | delayTimeErr {l : Label} {c1 : Cfg} {e1 : Entry} {i : Nat} {f : Fault} {err : Err} :
      DrawsOk sys l.draws → Ready sys c l.entry →
      l.entry.kind = .event → routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.ok (c1, e1, [])) → l.wdraws.drop (sys.nR c l.entry) = [] →
      ¬ dropHit (sys.active mask) e1 (c1.attemptsOf e1.event + 1) →
      delayFault (sys.active mask) e1 (c1.attemptsOf e1.event + 1) = some (i, f) →
      later e1 i f.by_ = .error err →
      Step sys mask c l (.err mask c)
  | deliverOk {l : Label} {c1 : Cfg} {e1 : Entry} {ws : List (Winner (sys.resolve l.draws))}
      {ms : List MState} {bs : Emitted} {w : World} {acts : List Act} {c2 c'' : Cfg} : DrawsOk sys l.draws →
      Ready sys c l.entry → l.entry.kind = .event →
      routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.ok (c1, e1, [])) →
      ¬ dropHit (sys.active mask) e1 (c1.attemptsOf e1.event + 1) →
      delayFault (sys.active mask) e1 (c1.attemptsOf e1.event + 1) = none →
      winners (sys.resolve l.draws) (sys.active mask) (c1.popEP (sys.active mask) sys.sig.machines l.entry e1) e1 = .ok ws →
      phase2 (sys.resolve l.draws) (c1.popEP (sys.active mask) sys.sig.machines l.entry e1) e1 ws c1.machines = .ok (ms, bs) →
      settleOut sys ((c1.popEP (sys.active mask) sys.sig.machines l.entry e1).commit sys.sig.machines ms bs).time ((c1.popEP (sys.active mask) sys.sig.machines l.entry e1).commit sys.sig.machines ms bs).machines (inMachineOrder sys.sig.machines bs)
        ((c1.popEP (sys.active mask) sys.sig.machines l.entry e1).commit sys.sig.machines ms bs).world = (w, acts) →
      DrawsFit (l.wdraws.drop (sys.nR c l.entry)) (holesOf acts) →
      fill { (c1.popEP (sys.active mask) sys.sig.machines l.entry e1).commit sys.sig.machines ms bs with world := w } acts (l.wdraws.drop (sys.nR c l.entry)) = .ok c2 →
      Dup (sys.active mask) e1 (c1.attemptsOf e1.event + 1) c2 c'' →
      Step sys mask c l (.run mask c'')
  | deliverErr {l : Label} {c1 : Cfg} {e1 : Entry} : DrawsOk sys l.draws →
      Ready sys c l.entry → l.entry.kind = .event →
      routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.ok (c1, e1, [])) →
      ¬ dropHit (sys.active mask) e1 (c1.attemptsOf e1.event + 1) →
      delayFault (sys.active mask) e1 (c1.attemptsOf e1.event + 1) = none →
      Fails (sys.resolve l.draws) (sys.active mask) (c1.popEP (sys.active mask) sys.sig.machines l.entry e1) e1
        (c1.attemptsOf e1.event + 1) (l.wdraws.drop (sys.nR c l.entry)) →
      Step sys mask c l (.err mask c)
  | routeErr {l : Label} {err : Err} : DrawsOk sys l.draws → Ready sys c l.entry → l.entry.kind = .event →
      routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.error (err, [])) →
      l.wdraws.drop (sys.nR c l.entry) = [] →
      Step sys mask c l (.err mask c)
  | worldOk {l : Label} {w : World} {acts : List Act} {c2 : Cfg} : DrawsOk sys l.draws →
      Ready sys c l.entry → l.entry.kind ≠ .event →
      worldStep sys (c.popW l.entry) l.entry = (w, acts) → DrawsFit l.wdraws (holesOf acts) →
      fill { c.popW l.entry with world := w } acts l.wdraws = .ok c2 →
      Step sys mask c l (.run mask c2)
  | worldErr {l : Label} {w : World} {acts : List Act} {err : Err} : DrawsOk sys l.draws →
      Ready sys c l.entry → l.entry.kind ≠ .event →
      worldStep sys (c.popW l.entry) l.entry = (w, acts) → DrawsFit l.wdraws (holesOf acts) →
      fill { c.popW l.entry with world := w } acts l.wdraws = .error err →
      Step sys mask c l (.err mask c)

/-- The delivery of a label: `none` when the draws are not in the supports or the entry is not
pending, minimal and not after `stopAt`; otherwise the executable delivery of the entry in the
system with the draws substituted. -/
def deliver (sys : Sys) (mask : List Bool) (c : Cfg) (l : Label) : Option (Except Err Cfg) :=
  if DrawsOk sys l.draws then
    match c.pending.idxOf? l.entry with
    | none => none
    | some k => deliverAt (sys.resolve l.draws) mask c k l.wdraws
  else none

/-- The transition system of a system: an initial state per fault mask (all-or-nothing per fault:
the mask is chosen once and kept; format 2's run is the all-true mask over the scenario's faults);
a step is `Step`. The error state has no successor. -/
def Sys.lts (sys : Sys) : LTS State Label where
  init s := ∃ mask, mask.length = sys.faults.length ∧ s = .run mask (sys.initCfg mask)
  step s l t := match s with
    | .run mask c => Step sys mask c l t
    | .err _ _ => False

/-! ### Basic facts -/

/-- **Non-vacuity.** Every system has an initial state (the all-true fault mask, for one). -/
theorem lts_nonVacuous (sys : Sys) : (Sys.lts sys).NonVacuous :=
  ⟨.run (List.replicate sys.faults.length true) (sys.initCfg _), _, List.length_replicate, rfl⟩

/-- **The error state has no successor.** -/
theorem err_deadlocked (sys : Sys) (m : List Bool) (c : Cfg) : (Sys.lts sys).Deadlocked (.err m c) :=
  fun _ _ h => h

/-- A step delivers a ready entry, with draws in the supports. -/
theorem Step.ready {sys : Sys} {m : List Bool} {c : Cfg} {l : Label} {t : State}
    (h : Step sys m c l t) : DrawsOk sys l.draws ∧ Ready sys c l.entry := by
  cases h <;> exact ⟨‹_›, ‹_›⟩

/-- **The fault mask is constant along steps.** -/
theorem mask_const {sys : Sys} {m : List Bool} {c : Cfg} {l : Label} {t : State}
    (h : (Sys.lts sys).step (.run m c) l t) : t.mask = m := by
  have h' : Step sys m c l t := h
  cases h' <;> rfl

/-- Under the empty mask no fault is active, and the initial configuration is the scenario's. -/
theorem initCfg_nil (sys : Sys) : sys.initCfg [] = sys.init := by
  have hf : ∀ l : List (Nat × Fault), l.filter (fun _ => false) = [] := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.filter, ih]
  simp [Sys.initCfg, Sys.active, hf]

/-- A system with no faults has exactly one initial state. -/
theorem init_of_no_faults {sys : Sys} (hf : sys.faults = []) {s : State} (h : (Sys.lts sys).init s) :
    s = .run [] sys.init := by
  obtain ⟨m, hm, rfl⟩ := h
  rw [hf] at hm
  rw [List.length_eq_zero_iff.mp hm, initCfg_nil]

/-- Only an index into the pending list labels a step. -/
theorem deliver_none_of_length_le (sys : Sys) (m : List Bool) (c : Cfg) {k : Nat}
    (h : c.pending.length ≤ k) (wds : List Nat) : deliverAt sys m c k wds = none := by
  simp only [deliverAt, deliverWith, List.getElem?_eq_none h]

/-- A configuration with nothing pending has no successor. -/
theorem deadlocked_of_pending_nil (sys : Sys) (m : List Bool) (c : Cfg) (h : c.pending = []) :
    (Sys.lts sys).Deadlocked (.run m c) := by
  intro l t hst
  have hr := (Step.ready (show Step sys m c l t from hst)).2.1
  rw [h] at hr
  cases hr

theorem idxOf?_facts : ∀ {l : List Entry} {e : Entry} {k : Nat}, l.idxOf? e = some k →
    l[k]? = some e ∧ l.eraseIdx k = l.erase e
  | [], e, k, h => by simp [List.idxOf?] at h
  | x :: xs, e, k, h => by
    by_cases hx : x = e
    · subst hx
      simp only [List.idxOf?_cons, beq_self_eq_true, if_true, Option.some.injEq] at h
      subst h
      simp [List.erase_cons]
    · have hb : (x == e) = false := by simpa using hx
      simp only [List.idxOf?_cons, hb, Bool.false_eq_true, if_false] at h
      cases hr : xs.idxOf? e with
      | none => rw [hr] at h; cases h
      | some j =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := idxOf?_facts hr
        refine ⟨by simpa using h1, ?_⟩
        simp [List.erase_cons, hb, h2]

theorem Cfg.pop_eq_popE {c : Cfg} {e : Entry} {k : Nat} (h : c.pending.idxOf? e = some k) :
    c.pop k e = c.popE e := by
  simp only [Cfg.pop, Cfg.popE, (idxOf?_facts h).2]

/-! ### What deciding routes changes -/

/-- The control state and variables of a machine (what a route decision leaves as it is). -/
def MState.core (x : MState) : Nat × List Val := (x.ctrl, x.vars)

/-- `c1` is `c` with only machines made live (keeping their control states and variables) and
counters changed: what a route decision does. -/
def Cfg.Frame (c c1 : Cfg) : Prop :=
  c1 = { c with machines := c1.machines, counters := c1.counters } ∧
    c1.machines.map MState.core = c.machines.map MState.core

theorem Cfg.Frame.refl (c : Cfg) : c.Frame c := ⟨rfl, rfl⟩

theorem Cfg.Frame.trans {c c1 c2 : Cfg} (h1 : c.Frame c1) (h2 : c1.Frame c2) : c.Frame c2 := by
  refine ⟨?_, h2.2.trans h1.2⟩
  rw [h2.1, h1.1]

theorem Cfg.Frame.pending {c c1 : Cfg} (h : c.Frame c1) : c1.pending = c.pending := by
  rw [h.1]
theorem Cfg.Frame.time {c c1 : Cfg} (h : c.Frame c1) : c1.time = c.time := by
  rw [h.1]
theorem Cfg.Frame.attempts {c c1 : Cfg} (h : c.Frame c1) : c1.attempts = c.attempts := by
  rw [h.1]
theorem Cfg.Frame.attCap {c c1 : Cfg} (h : c.Frame c1) : c1.attCap = c.attCap := by
  rw [h.1]
theorem Cfg.Frame.world {c c1 : Cfg} (h : c.Frame c1) : c1.world = c.world := by
  rw [h.1]
theorem Cfg.Frame.length {c c1 : Cfg} (h : c.Frame c1) : c1.machines.length = c.machines.length := by
  have := congrArg List.length h.2
  simpa using this

theorem routeDet_core {i : Nat} {r : Route} {e : Entry} {w : World} {st st' : RSt'} {p : Option Nat}
    (h : routeDet i r e w st = .ok (st', p)) : st'.1.map MState.core = st.1.map MState.core := by
  obtain ⟨ms, cs⟩ := st
  unfold routeDet at h
  dsimp only at h
  cases hb : r.by_ with
  | keyed f =>
    rw [hb] at h; dsimp only at h
    cases hv : lookupField f e.payload with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h; dsimp only at h
      cases hq : List.find? (fun m => (ms[m]?.bind fun x => x.key) == some v) (instsOf ms r.group) with
      | some m => rw [hq] at h; cases h; rfl
      | none =>
        rw [hq] at h; dsimp only at h
        cases hx : List.findSome? (fun m => match ms[m]? with
            | some x => if x.live then none else some (m, x)
            | none => none) r.group with
        | none => rw [hx] at h; cases h
        | some mx =>
          obtain ⟨m, x⟩ := mx
          rw [hx] at h
          cases h
          obtain ⟨w', _, hx'⟩ := List.exists_of_findSome?_eq_some hx
          have hget : ms[m]? = some x := by
            cases hq : ms[w']? with
            | none => rw [hq] at hx'; cases hx'
            | some y =>
              rw [hq] at hx'; dsimp only at hx'
              split at hx'
              · cases hx'
              · simp only [Option.some.injEq, Prod.mk.injEq] at hx'
                obtain ⟨rfl, rfl⟩ := hx'; exact hq
          obtain ⟨hlt, hx2⟩ := List.getElem?_eq_some_iff.mp hget
          apply List.ext_getElem
          · simp
          · intro j h1 h2
            simp only [List.getElem_map, List.getElem_set]
            split
            · rename_i hj; subst hj; simp [MState.core, hx2]
            · rfl
  | key f hh =>
    rw [hb] at h; dsimp only at h
    cases hv : lookupField f e.payload with
    | none => rw [hv] at h; cases h
    | some v => rw [hv] at h; cases h; rfl
  | roundRobin =>
    rw [hb] at h; dsimp only at h
    split at h
    · cases h; rfl
    · cases h; rfl
  | leastBusy res => rw [hb] at h; cases h; rfl
  | random => rw [hb] at h; cases h; rfl

theorem routeOne_core {i : Nat} {r : Route} {e : Entry} {w : World} {st st' : RSt'} {ds ds' : List Nat}
    {p : Option Nat} (h : routeOne i r e w st ds = some (.ok (st', p, ds'))) :
    st'.1.map MState.core = st.1.map MState.core := by
  unfold routeOne at h
  split at h
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  · cases hd : routeDet i r e w st with
    | error err => rw [hd] at h; cases h
    | ok x =>
      rw [hd] at h
      simp only [Except.map, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact routeDet_core hd

theorem routesFrom_core {e : Entry} {w : World} : ∀ {rs : List (Nat × Route)} {st st' : RSt'}
    {acc acc' : List (List Nat × Nat)} {ds ds' : List Nat},
    routesFrom e w rs st acc ds = some (.ok (st', acc', ds')) → st'.1.map MState.core = st.1.map MState.core
  | [], st, st', acc, acc', ds, ds', h => by
    simp only [routesFrom, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h; rfl
  | (i, r) :: rest, st, st', acc, acc', ds, ds', h => by
    simp only [routesFrom] at h
    split at h
    · cases h
    · cases h
    · rename_i st1 p d1 h1
      exact (routesFrom_core h).trans (routeOne_core h1)

/-- **Deciding routes changes only liveness, keys and counters**, and gives the entry its routes. -/
theorem routeOf_frame {sys : Sys} {c c1 : Cfg} {e e1 : Entry} {ds ds' : List Nat}
    (h : routeOf sys c e ds = some (.ok (c1, e1, ds'))) : c.Frame c1 ∧ e1 = { e with routes := e1.routes } := by
  unfold routeOf at h
  split at h
  · split at h
    · cases h
    · cases h
    · rename_i st rs rest h2
      simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨rfl, routesFrom_core h2⟩, rfl⟩
  · simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Cfg.Frame.refl _, rfl⟩

/-- Deciding routes reads only the machines, counters and world: from configurations that agree on
these, it decides the same, changing nothing else. -/
theorem routeOf_congr {sys : Sys} {c c' : Cfg} (e : Entry) (ds : List Nat) (hm : c.machines = c'.machines)
    (hc : c.counters = c'.counters) (hw : c.world = c'.world) :
    (routeOf sys c e ds = none ↔ routeOf sys c' e ds = none) ∧
    (∀ x, routeOf sys c e ds = some (.error x) ↔ routeOf sys c' e ds = some (.error x)) ∧
    (∀ c1 e1 r, routeOf sys c e ds = some (.ok (c1, e1, r)) →
      ∃ c1', routeOf sys c' e ds = some (.ok (c1', e1, r)) ∧
        c1' = { c' with machines := c1.machines, counters := c1.counters } ∧
        c1 = { c with machines := c1.machines, counters := c1.counters }) := by
  have hrf : routesFrom e c.world (sys.routesOf e.event) (c.machines, c.counters) [] ds =
      routesFrom e c'.world (sys.routesOf e.event) (c'.machines, c'.counters) [] ds := by rw [hm, hc, hw]
  unfold routeOf
  rw [hrf]
  split
  · cases routesFrom e c'.world (sys.routesOf e.event) (c'.machines, c'.counters) [] ds with
    | none => simp
    | some r =>
      cases r with
      | error x => simp
      | ok x =>
        obtain ⟨st, rs, rest⟩ := x
        refine ⟨by simp, by simp, ?_⟩
        intro c1 e1 r h
        simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, rfl, rfl, rfl⟩
  · refine ⟨by simp, by simp, ?_⟩
    intro c1 e1 r h
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨_, rfl, ?_, rfl⟩
    rw [hm, hc]
/-! ### Route draws fit their program -/

/-- The draws a route decision left. -/
def RRes.rest : Except (Err × List Nat) (RSt' × List (List Nat × Nat) × List Nat) → List Nat
  | .ok (_, _, r) => r
  | .error (_, r) => r

theorem drawsFit_cons {d : Nat} {ds : List Nat} {h : (Nat × Nat × Nat) × Dist}
    {hs : List ((Nat × Nat × Nat) × Dist)} : DrawsFit (d :: ds) (h :: hs) ↔ d ∈ h.2.drawSupport ∧ DrawsFit ds hs := by
  simp only [DrawsFit, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.mem_cons,
    forall_eq_or_imp]
  constructor
  · rintro ⟨hl, h1, h2⟩; exact ⟨h1, hl, h2⟩
  · rintro ⟨h1, hl, h2⟩; exact ⟨hl, h1, h2⟩

theorem mem_drawSupport_range {d n : Nat} (hn : 0 < n) : d ∈ (Dist.choice (List.range n)).drawSupport ↔ d < n := by
  have : (Dist.choice (List.range n)).drawSupport = List.range n := by
    unfold Dist.drawSupport Dist.support
    cases n with
    | zero => omega
    | succ k => simp [List.range_succ]
  rw [this, List.mem_range]

theorem routeDraws_pos {r : Route} {st : RSt'} (h : routeDraws r st = true) : 0 < (instsOf st.1 r.group).length := by
  unfold routeDraws at h
  split at h
  · cases hq : instsOf st.1 r.group with
    | nil => rw [hq] at h; cases h
    | cons _ _ => simp
  · cases h

/-- **Route draws fit their program**: a decision that used up its draws took one per hole, each a
position of an instance. -/
theorem routesFrom_fit {e : Entry} {w : World} : ∀ {rs : List (Nat × Route)} {st : RSt'}
    {acc : List (List Nat × Nat)} {ds : List Nat} {x}, routesFrom e w rs st acc ds = some x → RRes.rest x = [] →
      DrawsFit ds (routeHolesFrom e w rs st)
  | [], st, acc, ds, x, h, hr => by
    simp only [routesFrom, Option.some.injEq] at h
    subst h
    simp only [RRes.rest] at hr
    subst hr
    exact ⟨rfl, by simp⟩
  | (i, r) :: rest, st, acc, ds, x, h, hr => by
    simp only [routesFrom] at h
    unfold routeHolesFrom
    unfold routeOne at h
    by_cases hd : routeDraws r st = true
    · simp only [hd, if_true] at h ⊢
      cases ds with
      | nil => simp at h
      | cons d ds =>
        simp only [] at h
        by_cases hlt : d < (instsOf st.1 r.group).length
        · simp only [hlt, if_true] at h
          exact drawsFit_cons.mpr ⟨(mem_drawSupport_range (routeDraws_pos hd)).mpr hlt, routesFrom_fit h hr⟩
        · simp [hlt] at h
    · simp only [hd, Bool.false_eq_true, if_false] at h ⊢
      cases hq : routeDet i r e w st with
      | error err =>
        rw [hq] at h
        simp only [Except.map, Option.some.injEq] at h
        subst h
        simp only [RRes.rest] at hr
        subst hr
        exact ⟨rfl, by simp⟩
      | ok y =>
        rw [hq] at h
        simp only [Except.map] at h
        exact routesFrom_fit h hr

/-- **Route draws that fit their program decide**: the decision does not lack a draw and uses them
all. -/
theorem routesFrom_some {e : Entry} {w : World} : ∀ {rs : List (Nat × Route)} {st : RSt'}
    {acc : List (List Nat × Nat)} {ds : List Nat}, DrawsFit ds (routeHolesFrom e w rs st) →
      ∃ x, routesFrom e w rs st acc ds = some x ∧ RRes.rest x = []
  | [], st, acc, ds, h => by
    have : ds = [] := List.length_eq_zero_iff.mp (by simpa [routeHolesFrom] using h.1)
    subst this
    exact ⟨_, rfl, rfl⟩
  | (i, r) :: rest, st, acc, ds, h => by
    simp only [routesFrom]
    unfold routeHolesFrom at h
    unfold routeOne
    by_cases hd : routeDraws r st = true
    · simp only [hd, if_true] at h ⊢
      cases ds with
      | nil => exact absurd h.1 (by simp)
      | cons d ds =>
        obtain ⟨h1, h2⟩ := drawsFit_cons.mp h
        have hlt := (mem_drawSupport_range (routeDraws_pos hd)).mp h1
        simp only [hlt, if_true]
        exact routesFrom_some h2
    · simp only [hd, Bool.false_eq_true, if_false] at h ⊢
      cases hq : routeDet i r e w st with
      | error err =>
        rw [hq] at h
        have : ds = [] := List.length_eq_zero_iff.mp (by simpa using h.1)
        subst this
        exact ⟨_, rfl, rfl⟩
      | ok y =>
        rw [hq] at h
        simp only [Except.map]
        exact routesFrom_some h

/-- A route decision from a configuration takes exactly the route draws: every decision that is
not `none` and used its draws fits the program, and draws that fit it decide. -/
theorem routeOf_fit {sys : Sys} {c : Cfg} {e : Entry} {ds : List Nat} :
    ((∀ c1 e1, routeOf sys c e ds = some (.ok (c1, e1, [])) → DrawsFit ds (routeHoles sys c e)) ∧
     (∀ err, routeOf sys c e ds = some (.error (err, [])) → DrawsFit ds (routeHoles sys c e))) ∧
    (DrawsFit ds (routeHoles sys c e) →
      (∃ c1 e1, routeOf sys c e ds = some (.ok (c1, e1, []))) ∨ ∃ err, routeOf sys c e ds = some (.error (err, []))) := by
  unfold routeOf routeHoles
  by_cases ht : sys.toRoute e = true
  · simp only [ht, if_true]
    refine ⟨⟨fun c1 e1 h => ?_, fun err h => ?_⟩, fun hf => ?_⟩
    · split at h
      · cases h
      · cases h
      · rename_i st rs rest h2
        simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
        exact routesFrom_fit h2 h.2.2
    · split at h
      · cases h
      · rename_i y h2
        simp only [Option.some.injEq, Except.error.injEq] at h
        subst h
        exact routesFrom_fit h2 rfl
      · cases h
    · obtain ⟨x, hx, hr⟩ := routesFrom_some (acc := []) hf
      rw [hx]
      cases x with
      | ok y => obtain ⟨st, rs, rest⟩ := y; simp only [RRes.rest] at hr; subst hr; exact Or.inl ⟨_, _, rfl⟩
      | error y => obtain ⟨err, rest⟩ := y; simp only [RRes.rest] at hr; subst hr; exact Or.inr ⟨_, rfl⟩
  · simp only [ht, Bool.false_eq_true, if_false]
    refine ⟨⟨fun c1 e1 h => ?_, fun err h => ?_⟩, fun hf => ?_⟩
    · simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h; exact ⟨rfl, by simp⟩
    · cases h
    · have : ds = [] := List.length_eq_zero_iff.mp hf.1
      subst this
      exact Or.inl ⟨_, _, rfl⟩

/-- A system without routes decides none. -/
theorem routeOf_nil {sys : Sys} (h : sys.routes = []) (c : Cfg) (e : Entry) (ds : List Nat) :
    routeOf sys c e ds = some (.ok (c, e, ds)) := by
  have : sys.toRoute e = false := by
    simp [Sys.toRoute, Sys.routesOf, h]
  simp [routeOf, this]

/-- An entry with a target is not routed. -/
theorem routeOf_target {sys : Sys} {c : Cfg} {e : Entry} {ds : List Nat} (h : e.target.isSome) :
    routeOf sys c e ds = some (.ok (c, e, ds)) := by
  have : sys.toRoute e = false := by
    cases ht : e.target with
    | none => rw [ht] at h; cases h
    | some _ => simp [Sys.toRoute, ht]
  simp [routeOf, this]

/-- An entry whose routes are decided is not routed again. -/
theorem routeOf_routed {sys : Sys} {c : Cfg} {e : Entry} {ds : List Nat} (h : e.routes.isSome) :
    routeOf sys c e ds = some (.ok (c, e, ds)) := by
  have : sys.toRoute e = false := by
    cases ht : e.routes with
    | none => rw [ht] at h; cases h
    | some _ => simp [Sys.toRoute, ht]
  simp [routeOf, this]

theorem routeOf_nil_eq {sys : Sys} (h : sys.routes = []) {c c1 : Cfg} {e e1 : Entry} {ds r : List Nat}
    (hro : routeOf sys c e ds = some (.ok (c1, e1, r))) : c = c1 ∧ e = e1 ∧ ds = r := by
  rw [routeOf_nil h] at hro
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hro
  exact hro

/-- A system without routes takes no route draws. -/
theorem nR_nil {sys : Sys} (h : sys.routes = []) (c : Cfg) (e : Entry) : sys.nR c e = 0 := by
  have : sys.toRoute e = false := by simp [Sys.toRoute, Sys.routesOf, h]
  simp [Sys.nR, routeHoles, this]

theorem routeOf_nil' {sys : Sys} (h : sys.routes = []) (c : Cfg) (e : Entry) (ds : List Nat) :
    routeOf sys c e (ds.take (sys.nR c e)) = some (.ok (c, e, [])) := by
  rw [nR_nil h, List.take_zero]; exact routeOf_nil h c e []

@[simp] theorem resolve_routes (sys : Sys) (ds : List Nat) : (sys.resolve ds).routes = sys.routes := rfl

theorem routeOf_resolve (sys : Sys) (ds : List Nat) : routeOf (sys.resolve ds) = routeOf sys := rfl

theorem nR_resolve (sys : Sys) (ds : List Nat) : (sys.resolve ds).nR = sys.nR := rfl

/-- The route draws read only the machines, counters and world. -/
theorem routeHoles_congr {sys : Sys} {c c' : Cfg} {e : Entry} (hm : c.machines = c'.machines)
    (hc : c.counters = c'.counters) (hw : c.world = c'.world) : routeHoles sys c e = routeHoles sys c' e := by
  simp only [routeHoles, hm, hc, hw]

theorem routeHoles_resolve (sys : Sys) (ds : List Nat) : routeHoles (sys.resolve ds) = routeHoles sys := rfl

/-- Popping the delivered entry after deciding its routes. -/
theorem Frame.pop_eq_popE {c c1 : Cfg} {e e1 : Entry} {k : Nat} (hf : c.Frame c1)
    (he : e1 = { e with routes := e1.routes }) (hk : c.pending.idxOf? e = some k) :
    c1.pop k e1 = c1.popE e := by
  have h2 := (idxOf?_facts hk).2
  rw [he]
  simp only [Cfg.pop, Cfg.popE, hf.pending, h2, Cfg.bumpAttempts, Cfg.attemptsOf]

theorem popP_eq_popEP {c1 : Cfg} {e e1 : Entry} {k : Nat} (h : c1.pop k e1 = c1.popE e)
    (act : List (Nat × Fault)) (n : Nat) : c1.popP act n k e1 = c1.popEP act n e e1 := by
  unfold Cfg.popP Cfg.popEP; rw [h]

/-- A ready entry is at some index. -/
theorem Ready.idx {sys : Sys} {c : Cfg} {e : Entry} (h : Ready sys c e) :
    ∃ k, c.pending.idxOf? e = some k := by
  cases hk : c.pending.idxOf? e with
  | some k => exact ⟨k, rfl⟩
  | none => exact absurd h.1 (List.idxOf?_eq_none_iff.mp hk)

theorem ready_iff {sys : Sys} {c : Cfg} {e : Entry} :
    (c.pending.all (fun x => decide (e.time ≤ x.time)) && sys.stopAt.all (fun s => decide (e.time ≤ s))) = true ↔
      (∀ x ∈ c.pending, e.time ≤ x.time) ∧ ∀ s ∈ sys.stopAt, e.time ≤ s := by
  cases hs : sys.stopAt <;> simp [List.all_eq_true]


/-- **The executable delivery is proved against the relation**: a label delivers to `t` exactly
when it is a step of `Step`. -/
theorem deliver_eq_step {sys : Sys} {mask : List Bool} {c : Cfg} {l : Label} {t : State} :
    (deliver sys mask c l).map (outcome mask c) = some t ↔ Step sys mask c l t := by
  constructor
  · intro h
    unfold deliver at h
    split at h
    · rename_i hd
      split at h
      · cases h
      · rename_i k hk
        obtain ⟨hget, _⟩ := idxOf?_facts hk
        unfold deliverAt deliverWith at h
        rw [hget] at h
        simp only [] at h
        split at h
        · rename_i hc
          rw [ready_iff] at hc
          have hready : Ready sys c l.entry := ⟨List.mem_of_getElem? hget, hc⟩
          split at h
          · rename_i hkind
            rw [routeOf_resolve, nR_resolve] at h
            split at h
            · cases h
            · rename_i err rest hro
              split at h
              · rename_i hr0
                obtain ⟨rfl, hw0⟩ := hr0
                simp only [Option.map_some, Option.some.injEq] at h
                subst h
                exact Step.routeErr hd hready hkind hro hw0
              · cases h
            · rename_i c1 e1 wr hro
              split at h
              rotate_left
              · cases h
              rename_i hr0
              subst hr0
              obtain ⟨hfr, he1⟩ := routeOf_frame hro
              have hpop := Frame.pop_eq_popE hfr he1 hk
              have hpopP := popP_eq_popEP hpop
              unfold deliverEvent at h
              simp only [hpopP, hpop, resolve_active, resolve_sig] at h
              split at h
              · rename_i hdr
                split at h
                · rename_i hw0
                  simp only [Option.map_some, Option.some.injEq] at h
                  subst h
                  exact Step.drop hd hready hkind hro hw0 hdr
                · cases h
              · rename_i hdr
                split at h
                · rename_i i f hf
                  split at h
                  · rename_i hw0
                    simp only [Option.map_some, Option.some.injEq] at h
                    split at h
                    · rename_i err hl
                      subst h
                      exact Step.delayTimeErr hd hready hkind hro hw0 hdr hf hl
                    · rename_i cp hl
                      subst h
                      exact Step.delay hd hready hkind hro hw0 hdr hf hl
                  · cases h
                · rename_i hnone
                  split at h
                  · rename_i err hw
                    split at h
                    · rename_i hw0
                      simp only [Option.map_some, Option.some.injEq] at h
                      subst h
                      exact Step.deliverErr hd hready hkind hro hdr hnone (Fails.winners hw0 hw)
                    · cases h
                  · rename_i ws hw
                    split at h
                    · rename_i err hp
                      split at h
                      · rename_i hw0
                        simp only [Option.map_some, Option.some.injEq] at h
                        subst h
                        exact Step.deliverErr hd hready hkind hro hdr hnone (Fails.phase2 hw0 hw hp)
                      · cases h
                    · rename_i ms bs hp
                      unfold settleFill at h
                      split at h
                      · rename_i hfit
                        simp only [Option.map_some, Option.some.injEq] at h
                        unfold duplicate at h
                        split at h
                        · rename_i err hfill
                          simp only [outcome] at h
                          subst h
                          exact Step.deliverErr hd hready hkind hro hdr hnone (Fails.settle hw hp rfl hfit hfill)
                        · rename_i c2 hfill
                          split at h
                          · rename_i hdup
                            simp only [outcome] at h
                            subst h
                            exact Step.deliverOk hd hready hkind hro hdr hnone hw hp rfl hfit hfill (Dup.none hdup)
                          · rename_i i f hdup
                            split at h
                            · rename_i err hl
                              simp only [outcome] at h
                              subst h
                              exact Step.deliverErr hd hready hkind hro hdr hnone (Fails.dup hw hp rfl hfit hfill hdup hl)
                            · rename_i cp hl
                              simp only [outcome] at h
                              subst h
                              exact Step.deliverOk hd hready hkind hro hdr hnone hw hp rfl hfit hfill (Dup.some hdup hl)
                      · cases h
          · rename_i hne
            unfold worldFill at h
            split at h
            · rename_i hfit
              simp only [Option.map_some, Option.some.injEq] at h
              unfold outcome at h
              split at h
              · rename_i c2 hfill
                subst h
                exact Step.worldOk hd hready hne rfl hfit hfill
              · rename_i err hfill
                subst h
                exact Step.worldErr hd hready hne rfl hfit hfill
            · cases h
        · cases h
    · cases h
  · intro h
    obtain ⟨hd, hready⟩ := Step.ready h
    obtain ⟨k, hk⟩ := hready.idx
    obtain ⟨hget, _⟩ := idxOf?_facts hk
    have hc := (ready_iff (sys := sys) (c := c) (e := l.entry)).mpr hready.2
    unfold deliver
    rw [if_pos hd]
    simp only [hk]
    unfold deliverAt deliverWith
    rw [hget]
    simp only [resolve_active, resolve_stopAt, hc, if_true]
    cases h with
    | drop _ _ hkind hro hw0 hdr =>
      have hpop := Frame.pop_eq_popE (routeOf_frame hro).1 (routeOf_frame hro).2 hk
      have hpopP := popP_eq_popEP hpop
      rw [hkind]; simp only [routeOf_resolve, nR_resolve, hro, if_true]; unfold deliverEvent; simp only [hpopP, hpop, resolve_active, resolve_sig]
      unfold dropHit at hdr; rw [if_pos hdr, if_pos hw0]; rfl
    | delay _ _ hkind hro hw0 hdr hf hl =>
      have hpop := Frame.pop_eq_popE (routeOf_frame hro).1 (routeOf_frame hro).2 hk
      have hpopP := popP_eq_popEP hpop
      rw [hkind]; simp only [routeOf_resolve, nR_resolve, hro, if_true]; unfold deliverEvent; simp only [hpopP, hpop, resolve_active, resolve_sig]
      unfold dropHit at hdr; rw [if_neg hdr]; unfold delayFault at hf; rw [hf]; simp only [hw0, hl]; rfl
    | delayTimeErr _ _ hkind hro hw0 hdr hf hl =>
      have hpop := Frame.pop_eq_popE (routeOf_frame hro).1 (routeOf_frame hro).2 hk
      have hpopP := popP_eq_popEP hpop
      rw [hkind]; simp only [routeOf_resolve, nR_resolve, hro, if_true]; unfold deliverEvent; simp only [hpopP, hpop, resolve_active, resolve_sig]
      unfold dropHit at hdr; rw [if_neg hdr]; unfold delayFault at hf; rw [hf]; simp only [hw0, hl]; rfl
    | deliverOk _ _ hkind hro hdr hnone hw hp hs hfit hfill hdup =>
      have hpop := Frame.pop_eq_popE (routeOf_frame hro).1 (routeOf_frame hro).2 hk
      have hpopP := popP_eq_popEP hpop
      rw [hkind]; simp only [routeOf_resolve, nR_resolve, hro, if_true]; unfold deliverEvent; simp only [hpopP, hpop, resolve_active, resolve_sig]
      unfold dropHit at hdr; rw [if_neg hdr]; unfold delayFault at hnone; rw [hnone]; simp only [hw, hp]
      unfold settleFill
      simp only [settle_resolve, settleOut_resolve, resolve_sig, hs]
      rw [if_pos hfit]
      simp only [hfill, Option.map_some]
      cases hdup with
      | none h0 => unfold dupFault at h0; simp only [duplicate, h0]; rfl
      | some h0 hl => unfold dupFault at h0; simp only [duplicate, h0, hl]; rfl
    | deliverErr _ _ hkind hro hdr hnone hfail =>
      have hpop := Frame.pop_eq_popE (routeOf_frame hro).1 (routeOf_frame hro).2 hk
      have hpopP := popP_eq_popEP hpop
      rw [hkind]; simp only [routeOf_resolve, nR_resolve, hro, if_true]; unfold deliverEvent; simp only [hpopP, hpop, resolve_active, resolve_sig]
      unfold dropHit at hdr; rw [if_neg hdr]; unfold delayFault at hnone; rw [hnone]
      have hm : ∀ (x : Cfg) (a : List (Nat × Fault)) (n : Nat) (e' : Entry), (x.popEP a n l.entry e').machines = x.machines := fun _ _ _ _ => rfl
      cases hfail with
      | winners hw0 hw => simp only [hw, hw0]; rfl
      | phase2 hw0 hw hp =>
        rw [hm] at hp
        simp only [hw, hp, hw0]; rfl
      | settle hw hp hs hfit hfill =>
        rw [hm] at hp
        simp only [settle_resolve, settleOut_resolve, resolve_sig] at hs hfill
        simp only [hw, hp]
        unfold settleFill
        simp only [settle_resolve, settleOut_resolve, resolve_sig, hs]
        rw [if_pos hfit]
        simp only [hfill, Option.map_some, duplicate]; rfl
      | dup hw hp hs hfit hfill h0 hl =>
        rw [hm] at hp
        simp only [settle_resolve, settleOut_resolve, resolve_sig] at hs hfill
        simp only [hw, hp]
        unfold settleFill
        simp only [settle_resolve, settleOut_resolve, resolve_sig, hs]
        rw [if_pos hfit]
        unfold dupFault at h0
        simp only [hfill, Option.map_some, duplicate, h0, hl]; rfl
    | routeErr _ _ hkind hro hw0 =>
      rw [hkind]; simp only [routeOf_resolve, nR_resolve, hro, hw0, and_self, if_true]; rfl
    | worldOk _ _ hne hs hfit hfill =>
      split
      · rename_i heq; exact absurd heq hne
      · unfold worldFill
        simp only [worldStep_resolve, hs]
        rw [if_pos hfit]
        simp only [hfill, Option.map_some]; rfl
    | worldErr _ _ hne hs hfit hfill =>
      split
      · rename_i heq; exact absurd heq hne
      · unfold worldFill
        simp only [worldStep_resolve, hs]
        rw [if_pos hfit]
        simp only [hfill, Option.map_some]; rfl
/-- A step is a successful lookup in the executable delivery of the resolved system, at the index
of the entry. -/
theorem step_deliverAt {sys : Sys} {m : List Bool} {c : Cfg} {l : Label} {t : State}
    (h : Step sys m c l t) :
    ∃ k, (deliverAt (sys.resolve l.draws) m c k l.wdraws).map (outcome m c) = some t := by
  have h1 := (deliver_eq_step (sys := sys) (mask := m) (c := c) (l := l) (t := t)).mpr h
  unfold deliver at h1
  rw [if_pos (Step.ready h).1] at h1
  obtain ⟨k, hk⟩ := (Step.ready h).2.idx
  exact ⟨k, by simpa [hk] using h1⟩

/-- Inserting an entry into the queue only reorders: the result is a permutation of `e :: q`. -/
theorem insertByTime_perm (q : List Entry) (e : Entry) : (insertByTime q e).Perm (e :: q) := by
  induction q with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [insertByTime]
    split
    · exact List.Perm.refl _
    · exact ((ih.cons x).trans (List.Perm.swap e x xs))

/-! ### Phase 2 does not depend on the order of the winners -/

/-- The machines after phase 2, if it succeeds. -/
def machinesAfter (r : Except Err (List MState × Emitted)) : Option (List MState) :=
  r.toOption.map Prod.fst

theorem machinesAfter_cons_ok {sys : Sys} {c : Cfg} {e : Entry} {w : Winner sys}
    {ws : List (Winner sys)} {ms : List MState} {own st : MState} {out : Out}
    (hown : ms[w.mach.val]? = some own) (hf : fireOne sys c e w own = .ok (st, out)) :
    machinesAfter (phase2 sys c e (w :: ws) ms) =
      machinesAfter (phase2 sys c e ws (ms.set w.mach.val st)) := by
  simp only [phase2, hown, hf]
  cases phase2 sys c e ws (ms.set w.mach.val st) with
  | error err => rfl
  | ok r => rfl

/-- Two winners on distinct machines can be swapped. -/
theorem phase2_swap {sys : Sys} {c : Cfg} {e : Entry} (w₁ w₂ : Winner sys)
    (ws : List (Winner sys)) (ms : List MState) (hne : w₁.mach.val ≠ w₂.mach.val) :
    machinesAfter (phase2 sys c e (w₁ :: w₂ :: ws) ms) =
      machinesAfter (phase2 sys c e (w₂ :: w₁ :: ws) ms) := by
  have hne' : w₂.mach.val ≠ w₁.mach.val := fun h => hne h.symm
  have g₁ : ∀ s, (ms.set w₂.mach.val s)[w₁.mach.val]? = ms[w₁.mach.val]? :=
    fun _ => List.getElem?_set_ne hne'
  have g₂ : ∀ s, (ms.set w₁.mach.val s)[w₂.mach.val]? = ms[w₂.mach.val]? :=
    fun _ => List.getElem?_set_ne hne
  cases h₁ : ms[w₁.mach.val]? with
  | none =>
    cases h₂ : ms[w₂.mach.val]? with
    | none => simp [machinesAfter, Except.toOption, phase2, h₁, h₂]
    | some o₂ =>
      cases f₂ : fireOne sys c e w₂ o₂ with
      | error err => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₂]
      | ok r₂ => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₂, g₁]
  | some o₁ =>
    cases f₁ : fireOne sys c e w₁ o₁ with
    | error err =>
      cases h₂ : ms[w₂.mach.val]? with
      | none => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₁]
      | some o₂ =>
        cases f₂ : fireOne sys c e w₂ o₂ with
        | error err₂ => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₁, f₂]
        | ok r₂ => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₁, f₂, g₁]
    | ok r₁ =>
      obtain ⟨s₁, out₁⟩ := r₁
      cases h₂ : ms[w₂.mach.val]? with
      | none => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₁, g₂]
      | some o₂ =>
        cases f₂ : fireOne sys c e w₂ o₂ with
        | error err => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₁, f₂, g₂]
        | ok r₂ =>
          obtain ⟨s₂, out₂⟩ := r₂
          have h₂' : (ms.set w₁.mach.val s₁)[w₂.mach.val]? = some o₂ := by rw [g₂, h₂]
          have h₁' : (ms.set w₂.mach.val s₂)[w₁.mach.val]? = some o₁ := by rw [g₁, h₁]
          rw [machinesAfter_cons_ok h₁ f₁, machinesAfter_cons_ok h₂' f₂,
            machinesAfter_cons_ok h₂ f₂, machinesAfter_cons_ok h₁' f₁,
            List.set_comm s₁ s₂ hne]

/-- The machines of two winner lists are distinct when the second is a permutation of the first. -/
theorem nodup_map_of_perm {sys : Sys} {ws ws' : List (Winner sys)} (hp : ws.Perm ws')
    (hnd : (ws.map (·.mach)).Nodup) : (ws'.map (·.mach)).Nodup :=
  (hp.map (·.mach)).nodup hnd

/-- **Phase 2 is independent of the order of the winners, for every starting list.** -/
theorem phase2_perm_from {sys : Sys} {c : Cfg} {e : Entry} {ws ws' : List (Winner sys)}
    (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup) (ms : List MState) :
    machinesAfter (phase2 sys c e ws ms) = machinesAfter (phase2 sys c e ws' ms) := by
  induction hp generalizing ms with
  | nil => rfl
  | cons w _ ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    cases h : ms[w.mach.val]? with
    | none => simp only [machinesAfter, phase2, h]
    | some own =>
      cases f : fireOne sys c e w own with
      | error err => simp only [machinesAfter, phase2, h, f]
      | ok r =>
        obtain ⟨st, out⟩ := r
        rw [machinesAfter_cons_ok h f, machinesAfter_cons_ok h f]
        exact ih hnd' _
  | swap x y l =>
    have hne : y.mach ≠ x.mach := by
      have := (List.nodup_cons.mp hnd).1
      intro heq
      apply this
      simp only [List.map_cons, heq]
      exact List.mem_cons_self
    exact phase2_swap y x l ms (fun h => hne (Fin.ext h))
  | trans h₁₂ _ ih₁ ih₂ =>
    exact (ih₁ hnd ms).trans (ih₂ (nodup_map_of_perm h₁₂ hnd) ms)

/-- **Snapshot phase 2 is order-independent** (plan-M2, M2.1 and M2.7). When the winners are on
distinct machines (a machine is one instance: the instances of a counted behaviour are distinct
machines), the machines after phase 2 are the same for every order of the winners (or phase 2 fails
in both orders; which error is reported may depend on the order). Every expression reads other
machines, their control states and the aggregates `count`, `sum`, `min`, `max` over instances from
the start-of-step snapshot `c` (`Ref.eval`, `ctxOf`), so this holds with aggregates and replies.
The emitted blocks are `phase2_perm_emitted`; the whole delivery is `deliver_perm`. -/
theorem phase2_perm {sys : Sys} {c : Cfg} {e : Entry}
    {ws ws' : List (Winner sys)} (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup) :
    (phase2 sys c e ws c.machines).toOption.map Prod.fst =
      (phase2 sys c e ws' c.machines).toOption.map Prod.fst :=
  phase2_perm_from hp hnd c.machines

/-! ### The emitted blocks are permutations -/

/-- `phase2` succeeds exactly when `machinesAfter` is defined. -/
theorem phase2_ok_iff {sys : Sys} {c : Cfg} {e : Entry} {ws : List (Winner sys)}
    {ms : List MState} : (∃ r, phase2 sys c e ws ms = .ok r) ↔ (machinesAfter (phase2 sys c e ws ms)).isSome := by
  cases phase2 sys c e ws ms with
  | error err => simp [machinesAfter, Except.toOption]
  | ok r => simp [machinesAfter, Except.toOption]

theorem phase2_swap_emitted {sys : Sys} {c : Cfg} {e : Entry} (w₁ w₂ : Winner sys)
    (ws : List (Winner sys)) (ms : List MState) (hne : w₁.mach.val ≠ w₂.mach.val)
    {r r' : List MState × Emitted}
    (h : phase2 sys c e (w₁ :: w₂ :: ws) ms = .ok r)
    (h' : phase2 sys c e (w₂ :: w₁ :: ws) ms = .ok r') : r.2.Perm r'.2 := by
  have hne' : w₂.mach.val ≠ w₁.mach.val := fun h => hne h.symm
  -- In both orders the first two fires and the recursive call must succeed.
  cases h₁ : ms[w₁.mach.val]? with
  | none => simp only [phase2, h₁] at h; simp at h
  | some o₁ =>
  cases f₁ : fireOne sys c e w₁ o₁ with
  | error err => simp only [phase2, h₁, f₁] at h; simp at h
  | ok p₁ =>
  obtain ⟨s₁, out₁⟩ := p₁
  cases h₂ : ms[w₂.mach.val]? with
  | none => simp only [phase2, h₂] at h'; simp at h'
  | some o₂ =>
  cases f₂ : fireOne sys c e w₂ o₂ with
  | error err => simp only [phase2, h₂, f₂] at h'; simp at h'
  | ok p₂ =>
  obtain ⟨s₂, out₂⟩ := p₂
  have h₂' : (ms.set w₁.mach.val s₁)[w₂.mach.val]? = some o₂ := by
    rw [List.getElem?_set_ne hne, h₂]
  have h₁' : (ms.set w₂.mach.val s₂)[w₁.mach.val]? = some o₁ := by
    rw [List.getElem?_set_ne hne', h₁]
  have hc : (ms.set w₂.mach.val s₂).set w₁.mach.val s₁ =
      (ms.set w₁.mach.val s₁).set w₂.mach.val s₂ := (List.set_comm s₁ s₂ hne).symm
  simp only [phase2, h₁, f₁, h₂', f₂] at h
  simp only [phase2, h₂, f₂, h₁', f₁, hc] at h'
  cases hr : phase2 sys c e ws ((ms.set w₁.mach.val s₁).set w₂.mach.val s₂) with
  | error err => rw [hr] at h; simp at h
  | ok q =>
    obtain ⟨ms', outs⟩ := q
    rw [hr] at h h'
    have e1 := Except.ok.inj h
    have e2 := Except.ok.inj h'
    subst e1; subst e2
    exact List.Perm.swap _ _ _

/-- The emitted blocks in two orders are permutations, when both succeed. -/
theorem phase2_perm_emitted_from {sys : Sys} {c : Cfg} {e : Entry} {ws ws' : List (Winner sys)}
    (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup) (ms : List MState)
    {r r' : List MState × Emitted}
    (h : phase2 sys c e ws ms = .ok r) (h' : phase2 sys c e ws' ms = .ok r') : r.2.Perm r'.2 := by
  induction hp generalizing ms r r' with
  | nil =>
    simp only [phase2] at h h'
    rw [← Except.ok.inj h, ← Except.ok.inj h']
  | cons w _ ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    cases ho : ms[w.mach.val]? with
    | none => simp only [phase2, ho] at h; simp at h
    | some own =>
      cases f : fireOne sys c e w own with
      | error err => simp only [phase2, ho, f] at h; simp at h
      | ok p =>
        obtain ⟨st, out⟩ := p
        simp only [phase2, ho, f] at h h'
        cases hr : phase2 sys c e _ (ms.set w.mach.val st) with
        | error err => rw [hr] at h; simp at h
        | ok q =>
          cases hr' : phase2 sys c e _ (ms.set w.mach.val st) with
          | error err => rw [hr'] at h'; simp at h'
          | ok q' =>
            rw [hr] at h
            rw [hr'] at h'
            rw [← Except.ok.inj h, ← Except.ok.inj h']
            exact (ih hnd' _ hr hr').cons _
  | swap x y l =>
    have hne : y.mach ≠ x.mach := by
      have := (List.nodup_cons.mp hnd).1
      intro heq
      apply this
      simp only [List.map_cons, heq]
      exact List.mem_cons_self
    exact phase2_swap_emitted y x l ms (fun h => hne (Fin.ext h)) h h'
  | @trans l₁ l₂ l₃ h₁₂ _ ih₁ ih₂ =>
    have hnd₂ := nodup_map_of_perm h₁₂ hnd
    -- the middle order succeeds too, since its machines agree with the first
    have hm := phase2_perm_from (c := c) (e := e) h₁₂ hnd ms
    have hs : (machinesAfter (phase2 sys c e l₂ ms)).isSome := by
      rw [← hm]; simp [machinesAfter, h, Except.toOption]
    obtain ⟨r₂, h₂⟩ := phase2_ok_iff.mpr hs
    exact (ih₁ hnd ms h h₂).trans (ih₂ hnd₂ ms h₂ h')

/-- **The emitted blocks do not depend on the order of the winners** beyond a permutation, when
phase 2 succeeds in both orders. -/
theorem phase2_perm_emitted {sys : Sys} {c : Cfg} {e : Entry}
    {ws ws' : List (Winner sys)} (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup)
    {r r' : List MState × Emitted}
    (h : phase2 sys c e ws c.machines = .ok r) (h' : phase2 sys c e ws' c.machines = .ok r') :
    r.2.Perm r'.2 :=
  phase2_perm_emitted_from hp hnd c.machines h h'

/-! ### The winners of a step are on distinct machines -/

theorem finList_nodup : (n : Nat) → (finList n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    simp only [finList]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_map, not_exists, not_and]
      intro x _ h; exact absurd h (Fin.succ_ne_zero x)
    · exact List.pairwise_map.mpr ((finList_nodup n).imp fun h e => h (Fin.succ_inj.mp e))

theorem choose_mach {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    {m : Fin sys.sig.machines} {w : Winner sys}
    (h : choose sys act c e m = .ok (some w)) : w.mach = m := by
  unfold choose at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
    · cases h; rfl

theorem winnersOf_sublist {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry} :
    (ms : List (Fin sys.sig.machines)) → (ws : List (Winner sys)) →
    winnersOf sys act c e ms = .ok ws → (ws.map (·.mach)).Sublist ms
  | [], ws, h => by simp [winnersOf] at h; subst h; simp
  | m :: ms, ws, h => by
    simp only [winnersOf] at h
    split at h
    · cases h
    · rename_i w hw
      split at h
      · cases h
      · rename_i ws' hws
        have ih := winnersOf_sublist ms ws' hws
        cases h
        cases w with
        | none => exact ih.cons m
        | some w =>
          simp only [List.map_cons, choose_mach hw]
          exact ih.cons_cons m

/-- **The winners of a step are on distinct machines**, so `phase2_perm` and `phase2_perm_emitted`
apply to the winners every step computes. -/
theorem winners_nodup {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    {ws : List (Winner sys)} (h : winners sys act c e = .ok ws) : (ws.map (·.mach)).Nodup :=
  ((winnersOf_sublist _ ws h).trans (List.filter_sublist.trans List.filter_sublist)).nodup (finList_nodup _)

/-! ### The whole delivery does not depend on the order of the winners -/

/-- The blocks phase 2 returns are tagged with the winners' machines, in firing order. -/
theorem phase2_keys {sys : Sys} {c : Cfg} {e : Entry} :
    (ws : List (Winner sys)) → (ms : List MState) → (r : List MState × Emitted) →
    phase2 sys c e ws ms = .ok r → r.2.map (·.1) = ws.map (·.mach.val)
  | [], ms, r, h => by
    simp only [phase2] at h; cases h; rfl
  | w :: ws, ms, r, h => by
    simp only [phase2] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hr
          cases h
          simp only [List.map_cons]
          rw [phase2_keys ws _ _ hr]

/-- With distinct tags, the block of each machine does not depend on the order of the blocks. -/
theorem blockOf_perm {bs bs' : Emitted} (hp : bs.Perm bs') (hnd : (bs.map (·.1)).Nodup)
    (m : Nat) : blockOf m bs = blockOf m bs' := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    obtain ⟨i, out⟩ := x
    simp only [blockOf]
    rw [ih (List.nodup_cons.mp hnd).2]
  | swap x y l =>
    obtain ⟨i, out⟩ := x
    obtain ⟨j, out'⟩ := y
    have hne : j ≠ i := by
      have := (List.nodup_cons.mp hnd).1
      intro heq; apply this; simp [heq]
    simp only [blockOf]
    by_cases hj : j = m
    · by_cases hi : i = m
      · exact absurd (hj.trans hi.symm) hne
      · simp [hj, hi]
    · simp [hj]
  | trans h₁₂ _ ih₁ ih₂ =>
    exact (ih₁ hnd).trans (ih₂ ((h₁₂.map (·.1)).nodup hnd))

/-- Two results lead to the same state when they are both errors or the same configuration. -/
theorem outcome_eq_of_toOption {m : List Bool} {d : Cfg} {r r' : Except Err Cfg}
    (h : r.toOption = r'.toOption) : outcome m d r = outcome m d r' := by
  cases r <;> cases r' <;> simp_all [Except.toOption, outcome]

theorem duplicate_toOption {act : List (Nat × Fault)} {e : Entry} {att : Nat}
    {r r' : Except Err Cfg} (h : r.toOption = r'.toOption) :
    (duplicate act e att r).toOption = (duplicate act e att r').toOption := by
  cases r <;> cases r' <;> simp_all [Except.toOption, duplicate]

/-- The configuration after phase 2 does not depend on the order of the winners it fires. -/
theorem afterPhase2_perm {sys : Sys} {c0 : Cfg} {e : Entry} {ws ws' : List (Winner sys)}
    (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup) :
    (afterPhase2 sys c0 (phase2 sys c0 e ws' c0.machines)).toOption =
      (afterPhase2 sys c0 (phase2 sys c0 e ws c0.machines)).toOption := by
  have hm := phase2_perm (c := c0) (e := e) hp hnd
  cases h : phase2 sys c0 e ws c0.machines with
  | error err =>
    cases h' : phase2 sys c0 e ws' c0.machines with
    | error err' => rfl
    | ok r' => rw [h, h'] at hm; simp [Except.toOption] at hm
  | ok r =>
    cases h' : phase2 sys c0 e ws' c0.machines with
    | error err' => rw [h, h'] at hm; simp [Except.toOption] at hm
    | ok r' =>
      obtain ⟨ms, bs⟩ := r
      obtain ⟨ms', bs'⟩ := r'
      rw [h, h'] at hm
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at hm
      have hb : bs.Perm bs' := phase2_perm_emitted hp hnd h h'
      have hk : (bs.map (·.1)).Nodup := by
        rw [phase2_keys ws _ _ h]
        exact List.pairwise_map.mpr
          ((List.pairwise_map.mp hnd).imp fun hne heq => hne (Fin.ext heq))
      have hio : inMachineOrder sys.sig.machines bs' = inMachineOrder sys.sig.machines bs := by
        simp only [inMachineOrder]
        congr 1
        funext m
        exact (blockOf_perm hb hk m).symm
      have ht : ∀ x, isTimerOf (touchedOf bs') x = isTimerOf (touchedOf bs) x := by
        intro x
        have hp' : (touchedOf bs).Perm (touchedOf bs') := hb.flatMap_right _
        unfold isTimerOf
        split
        · simp only [decide_eq_decide]; exact hp'.mem_iff.symm
        · rfl
      have hf : c0.pending.filter (fun x => !isTimerOf (touchedOf bs') x) =
          c0.pending.filter (fun x => !isTimerOf (touchedOf bs) x) :=
        List.filter_congr (fun x _ => by rw [ht x])
      simp only [afterPhase2, Cfg.commit, hm, hio, hf]

/-- With phase 2 succeeding for two orders of the same winners, the commits and the operations
are equal. -/
theorem commit_perm {sys : Sys} {c0 : Cfg} {e : Entry} {ws ws' : List (Winner sys)}
    (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup) {ms ms' : List MState} {bs bs' : Emitted}
    (h : phase2 sys c0 e ws c0.machines = .ok (ms, bs))
    (h' : phase2 sys c0 e ws' c0.machines = .ok (ms', bs')) :
    c0.commit sys.sig.machines ms' bs' = c0.commit sys.sig.machines ms bs ∧
      inMachineOrder sys.sig.machines bs' = inMachineOrder sys.sig.machines bs := by
  have hm := phase2_perm (c := c0) (e := e) hp hnd
  rw [h, h'] at hm
  simp only [machinesAfter, Except.toOption, Option.map_some, Option.some.injEq] at hm
  have hb : bs.Perm bs' := phase2_perm_emitted hp hnd h h'
  have hk : (bs.map (·.1)).Nodup := by
    rw [phase2_keys ws _ _ h]
    exact List.pairwise_map.mpr
      ((List.pairwise_map.mp hnd).imp fun hne heq => hne (Fin.ext heq))
  have hio : inMachineOrder sys.sig.machines bs' = inMachineOrder sys.sig.machines bs := by
    simp only [inMachineOrder]
    congr 1
    funext m
    exact (blockOf_perm hb hk m).symm
  have ht : ∀ x, isTimerOf (touchedOf bs') x = isTimerOf (touchedOf bs) x := by
    intro x
    have hp' : (touchedOf bs).Perm (touchedOf bs') := hb.flatMap_right _
    unfold isTimerOf
    split
    · simp only [decide_eq_decide]; exact hp'.mem_iff.symm
    · rfl
  have hf : c0.pending.filter (fun x => !isTimerOf (touchedOf bs') x) =
      c0.pending.filter (fun x => !isTimerOf (touchedOf bs) x) :=
    List.filter_congr (fun x _ => by rw [ht x])
  refine ⟨?_, hio⟩
  simp only [Cfg.commit, hm, hf]

/-- The rest of a delivery after phase 2 does not depend on the order of the winners. -/
theorem afterP2_perm {sys : Sys} {c0 : Cfg} {e : Entry} {ws ws' : List (Winner sys)}
    (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup) (act : List (Nat × Fault)) (att : Nat)
    (wds : List Nat) (mask : List Bool) (d : Cfg) :
    (match phase2 sys c0 e ws' c0.machines with
      | .error err => if wds = [] then some (Except.error err) else none
      | .ok (ms, bs) => (settleFill sys (c0.commit sys.sig.machines ms bs) (inMachineOrder sys.sig.machines bs) wds).map
          (duplicate act e att)).map (outcome mask d) =
    (match phase2 sys c0 e ws c0.machines with
      | .error err => if wds = [] then some (Except.error err) else none
      | .ok (ms, bs) => (settleFill sys (c0.commit sys.sig.machines ms bs) (inMachineOrder sys.sig.machines bs) wds).map
          (duplicate act e att)).map (outcome mask d) := by
  have hm := phase2_perm (c := c0) (e := e) hp hnd
  cases h : phase2 sys c0 e ws c0.machines with
  | error err =>
    cases h' : phase2 sys c0 e ws' c0.machines with
    | error err' =>
      simp only []
      split <;> simp [outcome]
    | ok r' => rw [h, h'] at hm; simp [machinesAfter, Except.toOption] at hm
  | ok r =>
    cases h' : phase2 sys c0 e ws' c0.machines with
    | error err' => rw [h, h'] at hm; simp [machinesAfter, Except.toOption] at hm
    | ok r' =>
      obtain ⟨ms, bs⟩ := r
      obtain ⟨ms', bs'⟩ := r'
      obtain ⟨hc, ho⟩ := commit_perm hp hnd h h'
      simp only [hc, ho]

/-- **The delivery does not depend on the order of the winners.** Firing the winners a step
computes in any order `σ` chooses (any permutation, per configuration and entry) leads to the same
state as `deliverAt`: the same configuration (time, machines, pending list, attempt counts and
world all equal), or the error state in both, under every fault mask and with every world draws.
Which error is reported may depend on the order. Winners are instances (machines), and aggregates
over instances and resources are read from the start-of-step snapshot, so the statement covers
counted instances, aggregates, resources and replies: the operations phase 2 produces are applied
in machine order whatever the order of the winners. -/
theorem deliver_perm (sys : Sys) (σ : Cfg → Entry → List (Winner sys) → List (Winner sys))
    (hσ : ∀ c e ws, (σ c e ws).Perm ws) (mask : List Bool) (c : Cfg) (k : Nat) (wds : List Nat) :
    (deliverWith sys (fun c e ws ms => phase2 sys c e (σ c e ws) ms) mask c k wds).map (outcome mask c) =
      (deliverAt sys mask c k wds).map (outcome mask c) := by
  unfold deliverAt deliverWith
  cases c.pending[k]? with
  | none => rfl
  | some e =>
    simp only []
    split
    · split
      · cases routeOf sys c e (wds.take (sys.nR c e)) with
        | none => rfl
        | some r =>
          cases r with
          | error x => rfl
          | ok x =>
            obtain ⟨c1, e1, wr⟩ := x
            by_cases hwr : wr = []
            rotate_left
            · simp only [hwr, if_false]
            subst hwr
            simp only [if_true]
            unfold deliverEvent
            simp only []
            by_cases hdr : ((sys.active mask).any fun p => p.snd.hits [FKind.drop, FKind.lose] e1.event
                (c1.attemptsOf e1.event + 1) e1.time) = true
            · rw [if_pos hdr, if_pos hdr]
            · rw [if_neg hdr, if_neg hdr]
              cases List.find? (fun p => p.snd.hits [FKind.delay, FKind.retry] e1.event (c1.attemptsOf e1.event + 1) e1.time &&
                  !e1.done.contains p.fst) (sys.active mask) with
              | some p => rfl
              | none =>
                simp only []
                cases hw : winners sys (sys.active mask) (c1.popP (sys.active mask) sys.sig.machines k e1) e1 with
                | error err => rfl
                | ok ws => exact afterP2_perm (hσ _ _ ws).symm (winners_nodup hw) _ _ _ mask c
      · rfl
    · rfl


/-! ### A targeted entry is delivered only to its target -/

theorem winnersOf_mach {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry} :
    (ms : List (Fin sys.sig.machines)) → {ws : List (Winner sys)} →
    winnersOf sys act c e ms = .ok ws → ∀ w ∈ ws, w.mach ∈ ms
  | [], ws, h => by
    simp only [winnersOf] at h; cases h; intro w hw; simp at hw
  | m :: ms, ws, h => by
    simp only [winnersOf] at h
    split at h
    · cases h
    · rename_i w0 hc
      split at h
      · cases h
      · rename_i ws0 hrest
        have ih := winnersOf_mach ms hrest
        cases w0 with
        | none =>
          simp only [Except.ok.injEq] at h; subst h
          intro w hw; exact List.mem_cons_of_mem _ (ih w hw)
        | some w1 =>
          simp only [Except.ok.injEq] at h; subst h
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · have : w.mach = m := by
              simp only [choose] at hc
              split at hc
              · cases hc
              · split at hc
                · cases hc
                · cases hc
                · cases hc; rfl
            rw [this]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih w hw)

theorem winners_target {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry} {i : Nat}
    {ws : List (Winner sys)} (h : winners sys act c e = .ok ws) (ht : e.target = some i) :
    ∀ w ∈ ws, w.mach.val = i := by
  intro w hw
  have := winnersOf_mach _ h w hw
  simp only [addressed, List.mem_filter, ht, Option.all_some, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.2.1.symm

theorem phase2_get {sys : Sys} {c : Cfg} {e : Entry} {j : Nat} :
    (ws : List (Winner sys)) → (ms : List MState) → {ms' : List MState} → {bs : Emitted} →
    phase2 sys c e ws ms = .ok (ms', bs) → (∀ w ∈ ws, w.mach.val ≠ j) → ms'[j]? = ms[j]?
  | [], ms, ms', bs, h, _ => by simp only [phase2] at h; cases h; rfl
  | w :: ws, ms, ms', bs, h, hj => by
    simp only [phase2] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i own _ st out _ ms2 outs hrec
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          rw [phase2_get ws _ hrec (fun x hx => hj x (List.mem_cons_of_mem _ hx))]
          exact List.getElem?_set_ne (fun h => hj w List.mem_cons_self h)

/-! ### The pending list is a multiset: bisimulation up to permutation -/

/-- Configurations equal up to a permutation of the pending list. -/
def Cfg.Approx (c c' : Cfg) : Prop :=
  c.time = c'.time ∧ c.machines = c'.machines ∧
    (c.attempts = c'.attempts ∧ c.attCap = c'.attCap ∧ c.world = c'.world ∧ c.counters = c'.counters) ∧
    c.pending.Perm c'.pending

/-- States equal up to a permutation of the pending list. -/
def State.Approx : State → State → Prop
  | .run m c, .run m' c' => m = m' ∧ c.Approx c'
  | .err m c, .err m' c' => m = m' ∧ c.Approx c'
  | _, _ => False

theorem Cfg.Approx.refl (c : Cfg) : c.Approx c := ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, List.Perm.refl _⟩

theorem foldl_insertByTime_perm (l : List Entry) :
    ∀ p q : List Entry, p.Perm q → (l.foldl insertByTime p).Perm (l.foldl insertByTime q) := by
  induction l with
  | nil => intro p q h; exact h
  | cons x xs ih =>
    intro p q h
    exact ih _ _ ((insertByTime_perm p x).trans ((h.cons x).trans (insertByTime_perm q x).symm))

theorem Cfg.enq_approx {c c' : Cfg} (h : c.Approx c') (x : Entry) : (c.enq x).Approx (c'.enq x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, (insertByTime_perm _ _).trans ((h4.cons x).trans (insertByTime_perm _ _).symm)⟩

theorem Cfg.commit_approx {c c' : Cfg} (h : c.Approx c') (n : Nat) (ms : List MState) (bs : Emitted) :
    (c.commit n ms bs).Approx (c'.commit n ms bs) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, rfl, h3, h4.filter _⟩

theorem Cfg.popE_approx {c c' : Cfg} (h : c.Approx c') (e : Entry) : (c.popE e).Approx (c'.popE e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨rfl, h2, ⟨show c.bumpAttempts e.event = c'.bumpAttempts e.event by
    unfold Cfg.bumpAttempts Cfg.attemptsOf; rw [h3.1, h3.2.1], h3.2.1, h3.2.2.1, h3.2.2.2⟩, h4.erase e⟩

theorem Cfg.putAll_approx {c c' : Cfg} (h : c.Approx c') (outs : List Entry) :
    (c.putAll outs).Approx (c'.putAll outs) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, foldl_insertByTime_perm _ _ _ h4⟩

theorem Cfg.popEP_approx {c c' : Cfg} (h : c.Approx c') (act : List (Nat × Fault)) (n : Nat) (e e1 : Entry) :
    (c.popEP act n e e1).Approx (c'.popEP act n e e1) := by
  unfold Cfg.popEP
  rw [h.2.1]
  exact Cfg.putAll_approx (Cfg.popE_approx h e) _

theorem ctxOf_congr {c1 c2 : Cfg} (e : Entry) (own : MState) (h1 : c1.machines = c2.machines)
    (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) : ctxOf c1 e own = ctxOf c2 e own := by
  simp only [ctxOf, h1, h2, h3]

theorem runEffects_congr {S : Sig} {me : Fin S.machines} {c1 c2 : Cfg} (e : Entry)
    (h1 : c1.machines = c2.machines) (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) :
    ∀ (effs : List (Effect S me)) (own : MState), runEffects c1 e effs own = runEffects c2 e effs own
  | [], own => by simp only [runEffects]
  | .set v rhs :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest]
  | .emit ev after pl :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest, h2]
  | .timer n after ev pl :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest, h2]
  | .cancel n :: rest, own => by
    simp only [runEffects, runEffects_congr e h1 h2 h3 rest]
  | .reply ev after pl :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest, h2]
  | .request res cls units kind thenEv refused demand site pl :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest, opEntry, h2]
  | .release res cls units :: rest, own => by
    simp only [runEffects, runEffects_congr e h1 h2 h3 rest, opEntry, h2]
  | .send ev l fan rep size chk pl :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest, sendEntry, h2]

theorem fireOne_congr {sys : Sys} {c1 c2 : Cfg} (e : Entry) (w : Winner sys) (own : MState)
    (h1 : c1.machines = c2.machines) (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) :
    fireOne sys c1 e w own = fireOne sys c2 e w own := by
  simp only [fireOne, runEffects_congr e h1 h2 h3]

theorem phase2_congr {sys : Sys} {c1 c2 : Cfg} (e : Entry) (h1 : c1.machines = c2.machines)
    (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) :
    ∀ (ws : List (Winner sys)) (ms : List MState), phase2 sys c1 e ws ms = phase2 sys c2 e ws ms
  | [], ms => by simp only [phase2]
  | w :: ws, ms => by
    simp only [phase2, fireOne_congr e w _ h1 h2 h3]
    cases ms[w.mach.val]? with
    | none => rfl
    | some own =>
      simp only []
      cases fireOne sys c2 e w own with
      | error err => rfl
      | ok r => simp only [phase2_congr e h1 h2 h3 ws]

theorem scan_congr {sys : Sys} {act : List (Nat × Fault)} {c1 c2 : Cfg} (e : Entry)
    (m : Fin sys.sig.machines) (own : MState) (h1 : c1.machines = c2.machines)
    (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) :
    ∀ is : List (Fin (sys.trans m).length), scan sys act c1 e m own is = scan sys act c2 e m own is
  | [] => by simp only [scan]
  | i :: is => by
    simp only [scan, ctxOf_congr e own h1 h2 h3, scan_congr e m own h1 h2 h3 is]

theorem winnersOf_congr {sys : Sys} {act : List (Nat × Fault)} {c1 c2 : Cfg} (e : Entry)
    (h1 : c1.machines = c2.machines) (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) :
    ∀ ms : List (Fin sys.sig.machines), winnersOf sys act c1 e ms = winnersOf sys act c2 e ms
  | [] => by simp only [winnersOf]
  | m :: ms => by
    simp only [winnersOf, choose, h1, scan_congr e m _ h1 h2 h3, winnersOf_congr e h1 h2 h3 ms]

theorem winners_congr {sys : Sys} {act : List (Nat × Fault)} {c1 c2 : Cfg} (e : Entry)
    (h1 : c1.machines = c2.machines) (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) :
    winners sys act c1 e = winners sys act c2 e := by
  simp only [winners, winnersOf_congr e h1 h2 h3, h1]

theorem Cfg.Approx.symm {c c' : Cfg} (h : c.Approx c') : c'.Approx c :=
  ⟨h.1.symm, h.2.1.symm, ⟨h.2.2.1.1.symm, h.2.2.1.2.1.symm, h.2.2.1.2.2.1.symm, h.2.2.1.2.2.2.symm⟩,
    h.2.2.2.symm⟩

theorem Dup.approx {act : List (Nat × Fault)} {e : Entry} {att : Nat} {c1 c1' c2 : Cfg}
    (h : c1.Approx c1') (hd : Dup act e att c1 c2) : ∃ c2', Dup act e att c1' c2' ∧ c2.Approx c2' := by
  cases hd with
  | none h0 => exact ⟨c1', Dup.none h0, h⟩
  | some h0 hl => exact ⟨c1'.enq _, Dup.some h0 hl, Cfg.enq_approx h _⟩

theorem Cfg.withWorld_approx {c c' : Cfg} (h : c.Approx c') (w : World) :
    ({ c with world := w } : Cfg).Approx { c' with world := w } :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, rfl, h.2.2.1.2.2.2⟩, h.2.2.2⟩

theorem Cfg.popW_approx {c c' : Cfg} (h : c.Approx c') (e : Entry) : (c.popW e).Approx (c'.popW e) :=
  ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.erase e⟩

/-- Filling configurations equal up to a permutation of the pending list gives such
configurations, or the same error. -/
theorem crashOne_approx {c c' : Cfg} (h : c.Approx c') (fi m : Nat) (r : Option Nat) :
    (∀ c2 b, c.crashOne fi m r = .ok (c2, b) → ∃ c2', c'.crashOne fi m r = .ok (c2', b) ∧ c2.Approx c2') ∧
    (∀ err, c.crashOne fi m r = .error err → c'.crashOne fi m r = .error err) := by
  obtain ⟨ht, hm, hr, hp⟩ := h
  unfold Cfg.crashOne
  rw [hm, ht]
  cases c'.machines[m]? with
  | none =>
    refine ⟨fun c2 b hc => ?_, fun err he => by cases he⟩
    cases hc; exact ⟨_, rfl, ⟨ht, hm, hr, hp⟩⟩
  | some x =>
    simp only []
    by_cases hu : (x.live && x.up) = true
    · rw [if_pos hu, if_pos hu]
      cases r with
      | none =>
        refine ⟨fun c2 b hc => ?_, fun err he => by cases he⟩
        cases hc
        refine ⟨_, rfl, ?_⟩
        exact ⟨rfl, rfl, hr, hp.filter _⟩
      | some d =>
        simp only []
        by_cases hl : timeLimit ≤ c'.time + d
        · rw [if_pos hl, if_pos hl]
          exact ⟨fun c2 b hc => (by cases hc), fun err he => he⟩
        · rw [if_neg hl, if_neg hl]
          refine ⟨fun c2 b hc => ?_, fun err he => by cases he⟩
          cases hc
          refine ⟨_, rfl, Cfg.enq_approx ?_ _⟩
          exact ⟨rfl, rfl, hr, hp.filter _⟩
    · rw [if_neg hu, if_neg hu]
      refine ⟨fun c2 b hc => ?_, fun err he => by cases he⟩
      cases hc; exact ⟨_, rfl, ⟨ht, hm, hr, hp⟩⟩

theorem crashAll_approx {fi : Nat} {r : Option Nat} : (ms : List Nat) → {c c' : Cfg} → c.Approx c' → (any : Bool) →
    (∀ c2 b, c.crashAll fi r ms any = .ok (c2, b) → ∃ c2', c'.crashAll fi r ms any = .ok (c2', b) ∧ c2.Approx c2') ∧
    (∀ err, c.crashAll fi r ms any = .error err → c'.crashAll fi r ms any = .error err)
  | [], c, c', h, any => by
    refine ⟨fun c2 b hc => ?_, fun err he => ?_⟩
    · simp only [Cfg.crashAll, Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨c', rfl, h⟩
    · simp [Cfg.crashAll] at he
  | m :: ms, c, c', h, any => by
    obtain ⟨h1, h2⟩ := crashOne_approx h fi m r
    simp only [Cfg.crashAll]
    refine ⟨fun c2 b hc => ?_, fun err he => ?_⟩
    · split at hc
      · cases hc
      · rename_i c3 b3 h3
        obtain ⟨c3', h3', hA⟩ := h1 c3 b3 h3
        rw [h3']
        exact (crashAll_approx ms hA (any || b3)).1 c2 b hc
    · split at he
      · rename_i e3 h3; cases he; rw [h2 _ h3]
      · rename_i c3 b3 h3
        obtain ⟨c3', h3', hA⟩ := h1 c3 b3 h3
        rw [h3']
        exact (crashAll_approx ms hA (any || b3)).2 err he

theorem instOp_approx {c c' : Cfg} (h : c.Approx c') (o : IOp) :
    (∀ c2, c.instOp o = .ok c2 → ∃ c2', c'.instOp o = .ok c2' ∧ c2.Approx c2') ∧
    (∀ err, c.instOp o = .error err → c'.instOp o = .error err) := by
  cases o with
  | crash fi ms r n =>
    obtain ⟨h1, h2⟩ := crashAll_approx (fi := fi) (r := r) ms h false
    have ht := h.1
    simp only [Cfg.instOp]
    refine ⟨fun c2 hc => ?_, fun err he => ?_⟩
    · cases hcr : c.crashAll fi r ms false with
      | error e3 => simp only [hcr] at hc; cases hc
      | ok p =>
        obtain ⟨c3, b3⟩ := p
        simp only [hcr] at hc
        obtain ⟨c3', h3', hA⟩ := h1 c3 b3 hcr
        simp only [h3', ← ht]
        cases n with
        | none => cases hc; exact ⟨_, rfl, hA⟩
        | some q =>
          obtain ⟨ev, pl⟩ := q
          cases b3 with
          | true => cases hc; exact ⟨_, rfl, Cfg.enq_approx hA _⟩
          | false => cases hc; exact ⟨_, rfl, hA⟩
    · cases hcr : c.crashAll fi r ms false with
      | error e3 => simp only [hcr] at he; cases he; simp only [h2 _ hcr]
      | ok p =>
        obtain ⟨c3, b3⟩ := p
        simp only [hcr] at he
        cases n with
        | none => cases he
        | some q => obtain ⟨ev, pl⟩ := q; cases b3 <;> cases he
  | restart m k x =>
    obtain ⟨ht, hm, hr, hp⟩ := h
    simp only [Cfg.instOp]
    rw [hm]
    cases c'.machines[m]? with
    | none =>
      refine ⟨fun c2 hc => ?_, fun err he => by cases he⟩
      cases hc; exact ⟨_, rfl, ⟨ht, hm, hr, hp⟩⟩
    | some y =>
      simp only []
      by_cases hu : (!y.up && y.inc == k) = true
      · simp only [hu, ↓reduceIte]
        refine ⟨fun c2 hc => ?_, fun err he => by cases he⟩
        cases hc; exact ⟨_, rfl, ⟨ht, rfl, hr, hp⟩⟩
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun c2 hc => ?_, fun err he => by cases he⟩
        cases hc; exact ⟨_, rfl, ⟨ht, hm, hr, hp⟩⟩

theorem fill_approx : {c c' : Cfg} → c.Approx c' → (acts : List Act) → (ds : List Nat) →
    (∀ c2, fill c acts ds = .ok c2 → ∃ c2', fill c' acts ds = .ok c2' ∧ c2.Approx c2') ∧
    (∀ err, fill c acts ds = .error err → fill c' acts ds = .error err)
  | c, c', hA, [], ds => by
    refine ⟨fun c2 h => ?_, fun err h => ?_⟩
    · simp only [fill, Except.ok.injEq] at h; subst h; exact ⟨c', rfl, hA⟩
    · simp [fill] at h
  | c, c', h, .inst o :: as, ds => by
    simp only [fill]
    obtain ⟨h1, h2⟩ := instOp_approx h o
    refine ⟨fun c2 hc => ?_, fun err he => ?_⟩
    · split at hc
      · cases hc
      · rename_i c3 h3
        obtain ⟨c3', h3', hA⟩ := h1 c3 h3
        rw [h3']
        exact (fill_approx hA as ds).1 c2 hc
    · split at he
      · rename_i e3 h3; cases he; rw [h2 _ h3]
      · rename_i c3 h3
        obtain ⟨c3', h3', hA⟩ := h1 c3 h3
        rw [h3']
        exact (fill_approx hA as ds).2 err he
  | c, c', h, .ins _ _ _ e :: as, ds => by
    simp only [fill]
    exact fill_approx (Cfg.enq_approx h e) as ds
  | c, c', h, .hole ri r dm waited num den :: as, ds => by
    simp only [fill]
    rw [h.1]
    split
    · exact ⟨fun _ h => (by cases h), fun _ h => h⟩
    · split
      · exact ⟨fun _ h => (by cases h), fun _ h => h⟩
      · exact fill_approx (Cfg.enq_approx h _) as ds.tail
  | c, c', h, .rm ri rid :: as, ds => by
    simp only [fill]
    have hA : ({ c with pending := c.pending.filter (fun x => x.kind != .waitTimeout ri rid) } : Cfg).Approx
        { c' with pending := c'.pending.filter (fun x => x.kind != .waitTimeout ri rid) } :=
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.filter _⟩
    exact fill_approx hA as ds
  | c, c', h, .note _ :: as, ds => by
    simp only [fill]
    exact fill_approx h as ds
  | c, c', h, .fail _ :: as, ds => by
    simp only [fill]
    exact ⟨fun _ h => (by cases h), fun _ h => h⟩
  | c, c', h, .put e :: as, ds => by
    simp only [fill]
    exact fill_approx (Cfg.enq_approx h e) as ds
  | c, c', h, .prop l k ord _ m :: as, ds => by
    simp only [fill]
    have ht : c.propTime l k ord (ds.headD 0) = c'.propTime l k ord (ds.headD 0) := by
      unfold Cfg.propTime; rw [h.1, h.2.2.1.2.2.1]
    rw [ht]
    split
    · exact ⟨fun _ h => (by cases h), fun _ h => h⟩
    · have hA : (c.propagate l k ord (c'.propTime l k ord (ds.headD 0)) m).Approx
          (c'.propagate l k ord (c'.propTime l k ord (ds.headD 0)) m) := by
        have he := Cfg.enq_approx h (propEntry (c'.propTime l k ord (ds.headD 0)) m)
        unfold Cfg.propagate
        rw [h.2.2.1.2.2.1]
        exact Cfg.withWorld_approx he _
      exact fill_approx hA as ds.tail

theorem worldStep_congr {sys : Sys} {c1 c2 : Cfg} (e : Entry) (h1 : c1.time = c2.time)
    (h2 : c1.world = c2.world) : worldStep sys c1 e = worldStep sys c2 e := by
  unfold worldStep worldStepR
  rw [h1, h2]

/-- **The pending list is a multiset**: configurations that differ only by a permutation of the
pending list have the same steps, with the same labels, up to a permutation of the pending list of
the successors (the label names the entry, not its position). -/
theorem pending_perm_bisim {sys : Sys} {m : List Bool} {c c' : Cfg} {l : Label} {t : State}
    (hp : c.pending.Perm c'.pending) (ht : c.time = c'.time) (hm : c.machines = c'.machines)
    (ha : c.attempts = c'.attempts ∧ c.attCap = c'.attCap ∧ c.world = c'.world ∧ c.counters = c'.counters)
    (h : Step sys m c l t) :
    ∃ t', Step sys m c' l t' ∧ t'.Approx t := by
  have hca : c.Approx c' := ⟨ht, hm, ha, hp⟩
  have hca' : c'.Approx c := hca.symm
  have hrdy : ∀ {e}, Ready sys c e → Ready sys c' e := by
    intro e ⟨h1, h2, h3⟩
    exact ⟨hp.mem_iff.mp h1, fun x hx => h2 x (hp.mem_iff.mpr hx), h3⟩
  -- a route decision from `c` is one from `c'`, up to the permutation
  have hnR : sys.nR c' l.entry = sys.nR c l.entry := by
    simp only [Sys.nR]; rw [routeHoles_congr hm ha.2.2.2 ha.2.2.1]
  have hroute : ∀ {c1 e1 wr}, routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.ok (c1, e1, wr)) →
      ∃ c1', routeOf sys c' l.entry (l.wdraws.take (sys.nR c' l.entry)) = some (.ok (c1', e1, wr)) ∧
        c1.Approx c1' := by
    intro c1 e1 wr h
    rw [hnR]
    obtain ⟨c1', h', e', -⟩ :=
      (routeOf_congr (sys := sys) l.entry _ hm ha.2.2.2 ha.2.2.1).2.2 _ _ _ h
    refine ⟨c1', h', ?_⟩
    subst e'
    have hf := (routeOf_frame h).1
    exact ⟨hf.time.trans ht, rfl, ⟨hf.attempts.trans ha.1, hf.attCap.trans ha.2.1, hf.world.trans ha.2.2.1, rfl⟩,
      by rw [hf.pending]; exact hp⟩
  -- facts about configurations equal up to the permutation
  have gen : ∀ {d d' : Cfg}, d.Approx d' → ∀ e : Entry,
      d'.attemptsOf e.event = d.attemptsOf e.event ∧
      (∀ A n act s, winners s act (d'.popEP A n l.entry e) e = winners s act (d.popEP A n l.entry e) e) ∧
      (∀ A n s ws ms, phase2 s (d'.popEP A n l.entry e) e ws ms = phase2 s (d.popEP A n l.entry e) e ws ms) ∧
      (∀ A n ms bs, ((d'.popEP A n l.entry e).commit sys.sig.machines ms bs).world =
        ((d.popEP A n l.entry e).commit sys.sig.machines ms bs).world) := by
    intro d d' hA e
    have hpop := fun A n => Cfg.popEP_approx hA.symm A n l.entry e
    exact ⟨by simp only [Cfg.attemptsOf, hA.2.2.1.1],
      fun A n act s => winners_congr _ (hpop A n).2.1 (hpop A n).1 (hpop A n).2.2.1.2.2.1,
      fun A n s ws ms => phase2_congr _ (hpop A n).2.1 (hpop A n).1 (hpop A n).2.2.1.2.2.1 ws ms,
      fun _ _ _ _ => hA.2.2.1.2.2.1.symm⟩
  have hworld : c'.world = c.world := ha.2.2.1.symm
  cases h with
  | drop hd hr hk hro hw0 hdr =>
    obtain ⟨c1', hro', hA⟩ := hroute hro
    rw [← hnR] at hw0
    obtain ⟨hatt, -⟩ := gen hA _
    refine ⟨_, Step.drop hd (hrdy hr) hk hro' hw0 (by rwa [hatt]), ?_⟩
    exact ⟨rfl, Cfg.popE_approx hA.symm _⟩
  | delay hd hr hk hro hw0 hdr hf hl =>
    obtain ⟨c1', hro', hA⟩ := hroute hro
    rw [← hnR] at hw0
    obtain ⟨hatt, -⟩ := gen hA _
    refine ⟨_, Step.delay hd (hrdy hr) hk hro' hw0 (by rwa [hatt]) (by rwa [hatt]) hl, ?_⟩
    exact ⟨rfl, Cfg.enq_approx (Cfg.popE_approx hA.symm _) _⟩
  | delayTimeErr hd hr hk hro hw0 hdr hf hl =>
    obtain ⟨c1', hro', hA⟩ := hroute hro
    rw [← hnR] at hw0
    obtain ⟨hatt, -⟩ := gen hA _
    exact ⟨_, Step.delayTimeErr hd (hrdy hr) hk hro' hw0 (by rwa [hatt]) (by rwa [hatt]) hl, rfl, hca'⟩
  | @deliverOk c1 e1 ws ms bs w acts c2 c'' hd hr hk hro hdr hnone hw hp2 hs hfit hfill hdup =>
    obtain ⟨c1', hro', hA⟩ := hroute hro
    rw [← hnR] at hfit hfill
    obtain ⟨hatt, hwin, hph, hwd⟩ := gen hA _
    have hpop0 := Cfg.popEP_approx hA (sys.active m) sys.sig.machines l.entry e1
    obtain ⟨c2', hf2, hc2⟩ :=
      (fill_approx (Cfg.withWorld_approx (Cfg.commit_approx hpop0 sys.sig.machines _ _) _) _ _).1 _ hfill
    have hdup2 := hdup
    rw [← hatt] at hdup2
    obtain ⟨c3', hd3, hc3⟩ := Dup.approx hc2 hdup2
    refine ⟨_, Step.deliverOk hd (hrdy hr) hk hro' (by rwa [hatt]) (by rwa [hatt]) (by rw [hwin]; exact hw)
      (by rw [hph, ← hA.2.1]; exact hp2) (by rw [hwd]; exact hs) hfit hf2 hd3, rfl, hc3.symm⟩
  | @deliverErr c1 e1 hd hr hk hro hdr hnone hfail =>
    obtain ⟨c1', hro', hA⟩ := hroute hro
    rw [← hnR] at hfail
    obtain ⟨hatt, hwin, hph, hwd⟩ := gen hA _
    refine ⟨_, Step.deliverErr hd (hrdy hr) hk hro' (by rwa [hatt]) (by rwa [hatt]) ?_, rfl, hca'⟩
    rw [hatt]
    have hpop := Cfg.popE_approx hA.symm l.entry
    have hmach := hpop.2.1
    have hpop0 := Cfg.popEP_approx hA (sys.active m) sys.sig.machines l.entry e1
    cases hfail with
    | winners hw0 hw => exact Fails.winners hw0 ((hwin _ _ _ _).trans hw)
    | phase2 hw0 hw hp2 =>
      exact Fails.phase2 hw0 ((hwin _ _ _ _).trans hw)
        ((hph _ _ _ _ _).trans ((congrArg (phase2 _ _ _ _) hmach).trans hp2))
    | settle hw hp2 hs hfit hfill =>
      have hf2 := (fill_approx (Cfg.withWorld_approx (Cfg.commit_approx hpop0 sys.sig.machines _ _) _) _ _).2 _ hfill
      exact Fails.settle ((hwin _ _ _ _).trans hw)
        ((hph _ _ _ _ _).trans ((congrArg (phase2 _ _ _ _) hmach).trans hp2))
        (by simp only [settle_resolve, settleOut_resolve, resolve_sig] at hs ⊢; rw [hwd]; exact hs) hfit hf2
    | dup hw hp2 hs hfit hfill h0 hl =>
      obtain ⟨c2', hf2, _⟩ :=
        (fill_approx (Cfg.withWorld_approx (Cfg.commit_approx hpop0 sys.sig.machines _ _) _) _ _).1 _ hfill
      exact Fails.dup ((hwin _ _ _ _).trans hw)
        ((hph _ _ _ _ _).trans ((congrArg (phase2 _ _ _ _) hmach).trans hp2))
        (by simp only [settle_resolve, settleOut_resolve, resolve_sig] at hs ⊢; rw [hwd]; exact hs) hfit hf2 h0 hl
  | routeErr hd hr hk hro hw0 =>
    have hro' := ((routeOf_congr (sys := sys) l.entry _ hm ha.2.2.2 ha.2.2.1).2.1 _).mp hro
    rw [← hnR] at hro' hw0
    exact ⟨_, Step.routeErr hd (hrdy hr) hk hro' hw0, rfl, hca'⟩
  | worldOk hd hr hk hs hfit hfill =>
    have hpw := Cfg.popW_approx hca l.entry
    obtain ⟨c2', hf2, hc2⟩ := (fill_approx (Cfg.withWorld_approx hpw _) _ _).1 _ hfill
    have hs' : worldStep sys (c'.popW l.entry) l.entry = _ :=
      (worldStep_congr (c1 := c'.popW l.entry) (c2 := c.popW l.entry) l.entry rfl hworld).trans hs
    exact ⟨_, Step.worldOk hd (hrdy hr) hk hs' hfit hf2, rfl, hc2.symm⟩
  | worldErr hd hr hk hs hfit hfill =>
    have hpw := Cfg.popW_approx hca l.entry
    have hf2 := (fill_approx (Cfg.withWorld_approx hpw _) _ _).2 _ hfill
    have hs' : worldStep sys (c'.popW l.entry) l.entry = _ :=
      (worldStep_congr (c1 := c'.popW l.entry) (c2 := c.popW l.entry) l.entry rfl hworld).trans hs
    exact ⟨_, Step.worldErr hd (hrdy hr) hk hs' hfit hf2, rfl, hca'⟩

/-! ### Facts about settling -/

/-- An error of the world: a time or service time at or beyond `2^53`, or a release of more units
than held. -/
def Err.IsWorld (err : Err) : Prop :=
  err = .timeBound ∨ (∃ r, err = .serviceBound r ∨ err = .scaleBound r) ∨ ∃ r m c n h, err = .release r m c n h

/-- An action settling at `now` can take: an inserted entry is at `now` or later, and below `2^53`
when `now` is; a failure is an error of the world. -/
def ActOK (now : Nat) : Act → Prop
  | .ins _ _ _ e => now ≤ e.time ∧ (now < timeLimit → e.time < timeLimit)
  | .put e => now ≤ e.time ∧ (now < timeLimit → e.time < timeLimit)
  | .fail err => err.IsWorld
  | .inst _ => False
  | _ => True

/-- An action of a world step: one settling can take, or an operation on an instance. -/
def ActOKW (now : Nat) (a : Act) : Prop := ActOK now a ∨ a.isInst = true

theorem noInst_of_ok {now : Nat} {acts : List Act} (h : ∀ a ∈ acts, ActOK now a) :
    ∀ a ∈ acts, a.isInst = false := by
  intro a ha
  have := h a ha
  cases a <;> simp_all [Act.isInst, ActOK]

theorem releasesOf_ok {now ri : Nat} : (rels : List (Nat × Nat × Nat)) → (s : RSt) → (acts : List Act) →
    (∀ a ∈ acts, ActOK now a) → ∀ a ∈ (releasesOf ri rels s acts).2.1, ActOK now a
  | [], s, acts, h => by simpa [releasesOf] using h
  | (m, c, n) :: rest, s, acts, h => by
    simp only [releasesOf]
    split
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · simp only [List.mem_singleton] at ha; subst ha
        exact Or.inr (Or.inr ⟨_, _, _, _, _, rfl⟩)
    · refine releasesOf_ok rest _ _ (fun a ha => ?_)
      rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · simp only [List.mem_singleton] at ha; subst ha; trivial

theorem enqueuesOf_ok {now ri : Nat} {d : Res.ResourceDecl} :
    (reqs : List (Nat × Nat × Nat × Res.ReqKind × RInfo)) → (s : RSt) → (k : Nat) → (acts : List Act) →
    (∀ a ∈ acts, ActOK now a) → ∀ a ∈ (enqueuesOf now ri d reqs s k acts).2.2.1, ActOK now a
  | [], s, k, acts, h => by simpa [enqueuesOf] using h
  | (m, c, n, kind, info) :: rest, s, k, acts, h => by
    have h1 : ∀ a ∈ acts ++ [Act.note (.enqueued ri { id := k, owner := m, cls := c, units := n, since := now, kind := kind, info := info })], ActOK now a := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · simp only [List.mem_singleton] at ha; subst ha; trivial
    simp only [enqueuesOf]
    split
    · split
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact h1 a ha
        · simp only [List.mem_singleton] at ha; subst ha; exact Or.inl rfl
      · rename_i mw _ hlt
        refine enqueuesOf_ok rest _ _ _ (fun a ha => ?_)
        rcases List.mem_append.mp ha with ha | ha
        · exact h1 a ha
        · simp only [List.mem_singleton] at ha; subst ha
          exact ⟨Nat.le_add_right _ _, fun _ => Nat.lt_of_not_le hlt⟩
    · exact enqueuesOf_ok rest _ _ _ h1

theorem answerEntry_time (now : Nat) (d : Res.ResourceDecl) (r : RReq) (ev : Nat) (extra : List (String × Val)) :
    (answerEntry now d r ev extra).time = now := rfl

theorem grantsOf_ok {fs : List Fault} {now ri : Nat} {d : Res.ResourceDecl} :
    (outs : List (Res.Out Nat RInfo)) → ∀ a ∈ grantsOf fs now ri d outs, ActOK now a
  | [] => by simp [grantsOf]
  | .granted r occ :: rest => by
    simp only [grantsOf]
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ((rfl | ha) | rfl) | ha
    · trivial
    · split at ha
      · split at ha
        · simp only [List.mem_singleton] at ha; subst ha; exact Or.inr (Or.inl ⟨_, Or.inr rfl⟩)
        · simp only [List.mem_singleton] at ha; subst ha; trivial
      · simp only [List.mem_singleton] at ha; subst ha
        exact ⟨Nat.le_refl _, id⟩
    · trivial
    · exact grantsOf_ok rest a ha
  | .refused _ _ :: rest => by simp only [grantsOf]; exact grantsOf_ok rest
  | .dropped _ :: rest => by simp only [grantsOf]; exact grantsOf_ok rest

theorem removedOf_ok {now ri : Nat} {d : Res.ResourceDecl} :
    (rs : List RReq) → ∀ a ∈ removedOf now ri d rs, ActOK now a
  | [] => by simp [removedOf]
  | r :: rest => by
    simp only [removedOf]
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ((rfl | ha) | rfl) | ha
    · trivial
    · split at ha
      · simp only [List.mem_singleton] at ha; subst ha
        exact ⟨Nat.le_refl _, id⟩
      · simp at ha
    · trivial
    · exact removedOf_ok rest a ha

theorem settleOne_ok {fs : List Fault} {now ri : Nat} {d : Res.ResourceDecl} {ops : List (Nat × WOp)} {w : World} :
    ∀ a ∈ (settleOne fs now ri d ops w).2.1, ActOK now a := by
  unfold settleOne
  split
  · simp
  · simp only []
    have h0 : ∀ a ∈ ([] : List Act), ActOK now a := by simp
    split
    · exact releasesOf_ok _ _ _ h0
    · split
      · exact enqueuesOf_ok _ _ _ _ (releasesOf_ok _ _ _ h0)
      · intro a ha
        simp only [List.mem_append] at ha
        rcases ha with (ha | ha) | ha
        · exact enqueuesOf_ok _ _ _ _ (releasesOf_ok _ _ _ h0) a ha
        · exact grantsOf_ok _ a ha
        · exact removedOf_ok _ a ha

theorem settleAll_ok {fs : List Fault} {now : Nat} {ops : List (Nat × WOp)} {touched : List Nat} :
    (rs : List (Nat × Res.ResourceDecl)) → (w : World) → (acts : List Act) →
    (∀ a ∈ acts, ActOK now a) → ∀ a ∈ (settleAll fs now ops touched rs w acts).2, ActOK now a
  | [], w, acts, h => by simpa [settleAll] using h
  | (ri, d) :: rest, w, acts, h => by
    simp only [settleAll]
    split
    · split
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact h a ha
        · exact settleOne_ok a ha
      · refine settleAll_ok rest _ _ (fun a ha => ?_)
        rcases List.mem_append.mp ha with ha | ha
        · exact h a ha
        · exact settleOne_ok a ha
    · exact settleAll_ok rest w acts h

theorem settle_ok (sys : Sys) (now : Nat) (ops : List (Nat × WOp)) (touched : List Nat) (w : World) :
    ∀ a ∈ (settle sys now ops touched w).2, ActOK now a :=
  settleAll_ok _ _ _ (by simp)

theorem startOf_ok {L : Link} {li : Nat} {k : Option Nat} {m : Msg} {now : Nat} {w : World} :
    ∀ a ∈ (startOf L li k m now w).2.1, ActOK now a := by
  unfold startOf
  simp only []
  split
  · intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact Or.inl rfl
  · rename_i hlt
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨Nat.le_add_right _ _, fun _ => Nat.lt_of_not_le hlt⟩
    · trivial

theorem sendOne_ok {L : Link} {li : Nat} {fan : Bool} {k : Option Nat} {m : Msg} {now : Nat} {w : World} :
    ∀ a ∈ (sendOne L li fan k m now w).2.1, ActOK now a := by
  unfold sendOne
  split
  · intro a ha; simp only [List.mem_singleton] at ha; subst ha; trivial
  · simp only []
    split
    · exact startOf_ok
    · intro a ha
      simp only [List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | ⟨x, _, rfl⟩ <;> trivial

theorem sendTo_ok {L : Link} {li : Nat} {fan : Bool} {now : Nat} {m : Msg} :
    (rs : List (Option Nat × Option Nat)) → (w : World) → (acts : List Act) → (∀ a ∈ acts, ActOK now a) →
    ∀ a ∈ (sendTo L li fan now m rs w acts).2.1, ActOK now a
  | [], w, acts, h => by simpa [sendTo] using h
  | (k, tg) :: rest, w, acts, h => by
    simp only [sendTo]
    have h1 : ∀ a ∈ acts ++ (sendOne L li fan k { m with target := tg } now w).2.1, ActOK now a := by
      intro a ha; rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · exact sendOne_ok a ha
    split
    · exact h1
    · exact sendTo_ok rest _ _ h1

theorem outActs_ok {links : List Link} {now : Nat} {ms : List MState} : (outs : List Entry) →
    (∀ x ∈ outs, x.kind = .event → now ≤ x.time ∧ x.time < timeLimit) → (w : World) → (acts : List Act) →
    (∀ a ∈ acts, ActOK now a) → ∀ a ∈ (outActs links now ms outs w acts).2, ActOK now a
  | [], _, w, acts, h => by simpa [outActs] using h
  | x :: xs, hx, w, acts, h => by
    have hx' : ∀ y ∈ xs, y.kind = .event → now ≤ y.time ∧ y.time < timeLimit :=
      fun y hy => hx y (List.mem_cons_of_mem _ hy)
    simp only [outActs]
    split
    · rename_i hk
      refine outActs_ok xs hx' _ _ (fun a ha => ?_)
      rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · simp only [List.mem_singleton] at ha; subst ha
        obtain ⟨h1, h2⟩ := hx x List.mem_cons_self hk
        exact ⟨h1, fun _ => h2⟩
    · split
      · exact outActs_ok xs hx' _ _ h
      · split
        · exact sendTo_ok _ _ _ h
        · exact outActs_ok xs hx' _ _ (sendTo_ok _ _ _ h)
    · exact outActs_ok xs hx' _ _ h

theorem settleOut_ok (sys : Sys) (now : Nat) (ms : List MState) (outs : List Entry) (w : World)
    (hx : ∀ x ∈ outs, x.kind = .event → now ≤ x.time ∧ x.time < timeLimit) :
    ∀ a ∈ (settleOut sys now ms outs w).2, ActOK now a := by
  unfold settleOut
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact outActs_ok outs hx _ _ (by simp) a ha
  · exact settle_ok _ _ _ _ _ a ha

theorem worldStepR_ok (sys : Sys) (c0 : Cfg) (e : Entry) : ∀ a ∈ (worldStepR sys c0 e).2, ActOK c0.time a := by
  unfold worldStepR
  split
  · split
    · intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with (rfl | rfl) | ha
      · exact ⟨Nat.le_refl _, id⟩
      · trivial
      · exact settle_ok _ _ _ _ _ a ha
    · simp
  · split
    · split
      · simp
      · intro a ha
        simp only [List.mem_append] at ha
        rcases ha with (ha | ha) | ha
        · split at ha
          · simp only [List.mem_singleton] at ha; subst ha; exact ⟨Nat.le_refl _, id⟩
          · simp at ha
        · simp only [List.mem_singleton] at ha; subst ha; trivial
        · exact settle_ok _ _ _ _ _ a ha
    · simp
  · split
    · simp
    · split
      · simp only []
        split
        · exact settle_ok _ _ _ _ _
        · simp
      · simp
  · split
    · simp
    · dsimp only
      split
      · simp
      · split
        · intro a ha
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with (rfl | rfl) | ha
          · trivial
          · trivial
          · exact startOf_ok a ha
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> trivial
  · simp

theorem instActs_inst (sys : Sys) (e : Entry) : ∀ a ∈ sys.instActs e, a.isInst = true := by
  unfold Sys.instActs
  repeat' split
  all_goals simp [Act.isInst]

theorem worldStep_ok (sys : Sys) (c0 : Cfg) (e : Entry) : ∀ a ∈ (worldStep sys c0 e).2, ActOKW c0.time a := by
  intro a ha
  simp only [worldStep, List.mem_append] at ha
  rcases ha with ha | ha
  · exact Or.inl (worldStepR_ok _ _ _ a ha)
  · exact Or.inr (instActs_inst _ _ a ha)

/-- An operation on an instance of a world step is one of the entry's instance operations. -/
theorem worldStep_inst {sys : Sys} {c0 : Cfg} {e : Entry} {a : Act} (ha : a ∈ (worldStep sys c0 e).2)
    (hi : a.isInst = true) : a ∈ sys.instActs e := by
  simp only [worldStep, List.mem_append] at ha
  rcases ha with ha | ha
  · have := noInst_of_ok (worldStepR_ok sys c0 e) a ha
    rw [this] at hi; cases hi
  · exact ha

/-- A world entry addressed to machine `i` changes no other machine. -/
theorem worldStep_touches {sys : Sys} {c0 : Cfg} {e : Entry} {i : Nat} (ht : e.target = some i) {a : Act}
    (ha : a ∈ (worldStep sys c0 e).2) (j : Nat) (hj : j ≠ i) : a.touches j = false := by
  by_cases hi : a.isInst = true
  · have hm := worldStep_inst ha hi
    unfold Sys.instActs at hm
    revert hm
    split
    · split
      · simp
      · split
        · simp
        · split
          · rename_i hc; simp [ht] at hc
          · simp
    · split
      · rename_i f m _ ht'
        rw [ht] at ht'; cases ht'
        split
        · split
          · split
            · intro hm; simp only [List.mem_singleton] at hm; subst hm
              simp only [Act.touches, beq_eq_false_iff_ne]; exact fun h => hj h.symm
            · simp
          · simp
        · simp
      · simp
    · simp
  · exact touches_of_noInst (by simpa using hi) j

/-- A failing fill fails with an error of the world. -/
theorem fill_err : {c : Cfg} → {acts : List Act} → {ds : List Nat} → {err : Err} →
    fill c acts ds = .error err → (∀ a ∈ acts, ActOKW c.time a) → err.IsWorld
  | c, [], ds, err, h, _ => by simp [fill] at h
  | c, .inst o :: as, ds, err, h, ha => by
    simp only [fill] at h
    split at h
    · rename_i e1 h1; cases h; rw [instOp_err h1]; exact Or.inl rfl
    · rename_i c1 h1
      have ht := (instOp_core h1).1
      exact fill_err h (fun a h' => by rw [ht]; exact ha a (List.mem_cons_of_mem _ h'))
  | c, .ins _ _ _ e :: as, ds, err, h, ha => by
    simp only [fill] at h
    exact fill_err h (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, .hole ri r dm waited num den :: as, ds, err, h, ha => by
    simp only [fill] at h
    split at h
    · cases h; exact Or.inr (Or.inl ⟨_, Or.inl rfl⟩)
    · split at h
      · cases h; exact Or.inl rfl
      · exact fill_err h (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, .rm ri rid :: as, ds, err, h, ha => by
    simp only [fill] at h
    exact fill_err h (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, .note _ :: as, ds, err, h, ha => by
    simp only [fill] at h
    exact fill_err h (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, .fail e :: as, ds, err, h, ha => by
    simp only [fill] at h; cases h
    rcases ha _ List.mem_cons_self with h | h
    · exact h
    · simp [Act.isInst] at h
  | c, .put e :: as, ds, err, h, ha => by
    simp only [fill] at h
    exact fill_err h (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, .prop l k ord _ m :: as, ds, err, h, ha => by
    simp only [fill] at h
    split at h
    · cases h; exact Or.inl rfl
    · exact fill_err h (fun a h' => ha a (List.mem_cons_of_mem _ h'))

theorem Err.IsWorld.ne_shape {err : Err} (h : err.IsWorld) : err ≠ .shape := by
  rcases h with rfl | ⟨_, rfl | rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> intro h <;> cases h

theorem Err.IsWorld.ne_sort {err : Err} (h : err.IsWorld) : err ≠ .sort := by
  rcases h with rfl | ⟨_, rfl | rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> intro h <;> cases h

/-- The entries a transition emits are at the snapshot's time or later, and below `2^53`. -/
theorem runEffects_times {S : Sig} {me : Fin S.machines} {c : Cfg} {e : Entry} :
    (effs : List (Effect S me)) → (own : MState) → (r : MState × Out) →
    runEffects c e effs own = .ok r → ∀ x ∈ r.2.1, x.kind = .event → c.time ≤ x.time ∧ x.time < timeLimit
  | [], own, r, h => by simp only [runEffects] at h; cases h; simp
  | .set v rhs :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · exact runEffects_times rest _ r h
        · cases h
  | .emit ev after pl :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i st outs tn hr
          cases h
          intro x hx hk
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨Nat.le_add_right _ _, Nat.lt_of_not_le hl⟩
          · exact runEffects_times rest own (st, outs, tn) hr x hx hk
  | .timer n after ev pl :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i st outs tn hr
          cases h
          intro x hx hk
          have ih := runEffects_times rest own (st, outs, tn) hr
          split at hx
          · exact ih x hx hk
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨Nat.le_add_right _ _, Nat.lt_of_not_le hl⟩
            · exact ih x hx hk
  | .cancel n :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · rename_i st outs tn hr
      cases h
      exact runEffects_times rest own (st, outs, tn) hr
  | .reply ev after pl :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i st outs tn hr
            cases h
            intro x hx hk
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨Nat.le_add_right _ _, Nat.lt_of_not_le hl⟩
            · exact runEffects_times rest own (st, outs, tn) hr x hx hk
  | .request _ _ _ _ _ _ _ _ pl :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i st outs tn hr
        cases h
        intro x hx hk
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [opEntry] at hk
        · exact runEffects_times rest own (st, outs, tn) hr x hx hk
  | .release _ _ _ :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · rename_i st outs tn hr
      cases h
      intro x hx hk
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [opEntry] at hk
      · exact runEffects_times rest own (st, outs, tn) hr x hx hk
  | .send _ _ _ _ _ _ _ :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i st outs tn hr
            cases h
            intro x hx hk
            rcases List.mem_cons.mp hx with rfl | hx
            · simp [sendEntry] at hk
            · exact runEffects_times rest own (st, outs, tn) hr x hx hk

theorem phase2_times {sys : Sys} {c : Cfg} {e : Entry} :
    (ws : List (Winner sys)) → (ms : List MState) → (r : List MState × Emitted) →
    phase2 sys c e ws ms = .ok r → ∀ b ∈ r.2, ∀ x ∈ b.2.1, x.kind = .event → c.time ≤ x.time ∧ x.time < timeLimit
  | [], ms, r, h => by simp only [phase2] at h; cases h; simp
  | w :: ws, ms, r, h => by
    simp only [phase2] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i st out hf
        split at h
        · cases h
        · rename_i ms' outs hr
          cases h
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · simp only [fireOne] at hf
            split at hf
            · cases hf
            · rename_i st' out' hre
              cases hf
              exact runEffects_times _ _ (st', out) hre
          · exact phase2_times ws _ (ms', outs) hr b hb

theorem blockOf_mem {x : Entry} {m : Nat} : (bs : Emitted) → x ∈ blockOf m bs → ∃ b ∈ bs, x ∈ b.2.1
  | [], h => by simp [blockOf] at h
  | (i, out) :: bs, h => by
    simp only [blockOf] at h
    split at h
    · exact ⟨(i, out), List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hx⟩ := blockOf_mem bs h
      exact ⟨b, List.mem_cons_of_mem _ hb, hx⟩

theorem inMachineOrder_mem {x : Entry} {n : Nat} {bs : Emitted} (h : x ∈ inMachineOrder n bs) :
    ∃ b ∈ bs, x ∈ b.2.1 := by
  simp only [inMachineOrder, List.mem_flatMap] at h
  obtain ⟨m, _, hx⟩ := h
  exact blockOf_mem bs hx

theorem phase2_out_times {sys : Sys} {c : Cfg} {e : Entry} {ws : List (Winner sys)} {ms0 ms : List MState}
    {bs : Emitted} (hp : phase2 sys c e ws ms0 = .ok (ms, bs)) (n : Nat) :
    ∀ x ∈ inMachineOrder n bs, x.kind = .event → c.time ≤ x.time ∧ x.time < timeLimit := by
  intro x hx hk
  obtain ⟨b, hb, hx⟩ := inMachineOrder_mem hx
  exact phase2_times _ _ _ hp b hb x hx hk

/-! ### The forms of a delivery -/

/-- **A targeted entry (reply, timer) is delivered only to its target instance**: no other
machine changes in a step that delivers an entry with target `i`. -/
theorem target_only {sys : Sys} {m : List Bool} {c c' : Cfg} {l : Label} {i : Nat}
    (h : Step sys m c l (.run m c')) (ht : l.entry.target = some i) :
    ∀ j, j ≠ i → c'.machines[j]? = c.machines[j]? := by
  intro j hj
  have hr0 := routeOf_target (sys := sys) (c := c) (e := l.entry) (ds := l.wdraws.take (sys.nR c l.entry))
    (by simp [ht])
  cases h with
  | drop _ _ _ hro =>
    rw [hr0] at hro; simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hro
    obtain ⟨rfl, -, -⟩ := hro; rfl
  | delay _ _ _ hro =>
    rw [hr0] at hro; simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hro
    obtain ⟨rfl, -, -⟩ := hro; rfl
  | @deliverOk c1 e1 ws ms bs w acts c2 c'' _ _ _ hro _ _ hw hp hs _ hfill hdup =>
    rw [hr0] at hro; simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hro
    obtain ⟨rfl, rfl, -⟩ := hro
    have hok : ∀ a ∈ acts, ActOK ((c.popEP (sys.active m) sys.sig.machines l.entry l.entry).commit sys.sig.machines ms bs).time a := by
      have := settleOut_ok sys ((c.popEP (sys.active m) sys.sig.machines l.entry l.entry).commit sys.sig.machines ms bs).time
        ((c.popEP (sys.active m) sys.sig.machines l.entry l.entry).commit sys.sig.machines ms bs).machines (inMachineOrder sys.sig.machines bs)
        ((c.popEP (sys.active m) sys.sig.machines l.entry l.entry).commit sys.sig.machines ms bs).world (phase2_out_times hp _)
      rw [hs] at this; exact this
    have hms := phase2_get _ _ hp (fun w hw' => by
      rw [winners_target hw ht w hw']; exact fun h => hj h.symm)
    have hc : ∀ cc : Cfg, ∀ cc', (Dup (sys.active m) l.entry (c.attemptsOf l.entry.event + 1) cc cc') →
        cc'.machines = cc.machines := by
      intro cc cc' hd
      cases hd <;> rfl
    rw [hc _ _ hdup, fill_untouched hfill j (fun a ha => touches_of_noInst (noInst_of_ok hok a ha) j)]
    exact hms
  | worldOk _ _ _ hws _ hfill =>
    rw [fill_untouched hfill j (fun a ha => worldStep_touches ht (by rw [hws]; exact ha) j hj)]; rfl

/-- **What a successful delivery can produce**: the delivered entry `e` has minimal time and is not
after `stopAt`. For an event entry, the new configuration is `c` with `e` popped (a drop), plus a
later copy of `e` (a delay), or the commit of phase 2's result with the world settled, possibly
plus a later copy of `e` (a duplicate). For an entry of the world, it is the world's step. -/
theorem deliver_ok_form {sys : Sys} {mask : List Bool} {c c' : Cfg} {k : Nat} {wds : List Nat}
    (h : deliverAt sys mask c k wds = some (.ok c')) :
    ∃ e c1 e1 wr, c.pending[k]? = some e ∧ (∀ x ∈ c.pending, e.time ≤ x.time) ∧ c.Frame c1 ∧
      e1 = { e with routes := e1.routes } ∧
      ((c' = c1.pop k e1 ∨
       (∃ i b cp, later e1 i b = .ok cp ∧ c' = (c1.pop k e1).enq cp) ∨
       ∃ ws ms bs c2, phase2 sys (c1.popP (sys.active mask) sys.sig.machines k e1) e1 ws c1.machines = .ok (ms, bs) ∧
         fill { (c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs with
                world := (settleOut sys ((c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs).time ((c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs).machines (inMachineOrder sys.sig.machines bs)
                  ((c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs).world).1 }
           (settleOut sys ((c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs).time ((c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs).machines (inMachineOrder sys.sig.machines bs)
             ((c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs).world).2 wr = .ok c2 ∧
         (c' = c2 ∨ ∃ i b cp, later e1 i b = .ok cp ∧ c' = c2.enq cp)) ∨
       fill { c.popW e with world := (worldStep sys (c.popW e) e).1 } (worldStep sys (c.popW e) e).2 wds = .ok c') := by
  unfold deliverAt deliverWith at h
  split at h
  · cases h
  · rename_i e he
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      split at h
      · split at h
        · cases h
        · split at h <;> cases h
        · rename_i c1 e1 wr hro
          split at h
          rotate_left
          · cases h
          obtain ⟨hfr, he1⟩ := routeOf_frame hro
          refine ⟨e, c1, e1, wds.drop (sys.nR c e), he, hc.1, hfr, he1, ?_⟩
          unfold deliverEvent at h
          simp only [] at h
          refine Or.inl ?_
          split at h
          · split at h
            · cases h; exact Or.inl rfl
            · cases h
          · split at h
            · split at h
              · simp only [Option.some.injEq] at h
                split at h
                · cases h
                · rename_i cp hcp; cases h; exact Or.inr (Or.inl ⟨_, _, cp, hcp, rfl⟩)
              · cases h
            · split at h
              · split at h <;> cases h
              · rename_i ws _
                split at h
                · split at h <;> cases h
                · rename_i ms bs hp
                  unfold settleFill at h
                  split at h
                  · simp only [Option.map_some, Option.some.injEq] at h
                    unfold duplicate at h
                    split at h
                    · cases h
                    · rename_i c2 hfill
                      refine Or.inr (Or.inr ⟨ws, ms, bs, c2, hp, hfill, ?_⟩)
                      split at h
                      · cases h; exact Or.inl rfl
                      · split at h
                        · cases h
                        · rename_i cp hcp; cases h; exact Or.inr ⟨_, _, cp, hcp, rfl⟩
                  · cases h
      · refine ⟨e, c, e, wds, he, hc.1, Cfg.Frame.refl c, rfl, Or.inr ?_⟩
        unfold worldFill at h
        split at h
        · simp only [Option.some.injEq] at h
          cases h' : fill { c.popW e with world := (worldStep sys (c.popW e) e).1 } (worldStep sys (c.popW e) e).2 wds with
          | error err => rw [h'] at h; cases h
          | ok c2 => rw [h'] at h; cases h; rfl
        · cases h
    · cases h

/-- An error of route decision: an entry without the field a route is keyed by, or a keyed
behaviour that has all its instances. -/
def Err.IsRoute (err : Err) : Prop := ∃ i, err = .routeField i ∨ err = .routeFull i

theorem routeDet_err {i : Nat} {r : Route} {e : Entry} {w : World} {st : RSt'} {er : Err}
    (h : routeDet i r e w st = .error er) : er.IsRoute := by
  unfold routeDet at h
  dsimp only at h
  cases hb : r.by_ with
  | keyed f =>
    rw [hb] at h; dsimp only at h
    cases hv : lookupField f e.payload with
    | none => rw [hv] at h; cases h; exact ⟨i, Or.inl rfl⟩
    | some v =>
      rw [hv] at h; dsimp only at h
      cases hq : List.find? (fun m => (st.1[m]?.bind fun x => x.key) == some v) (instsOf st.1 r.group) with
      | some m => rw [hq] at h; cases h
      | none =>
        rw [hq] at h; dsimp only at h
        cases hx : List.findSome? (fun m => match st.1[m]? with
            | some x => if x.live then none else some (m, x)
            | none => none) r.group with
        | none => rw [hx] at h; cases h; exact ⟨i, Or.inr rfl⟩
        | some mx => rw [hx] at h; cases h
  | key f hh =>
    rw [hb] at h; dsimp only at h
    cases hv : lookupField f e.payload with
    | none => rw [hv] at h; cases h; exact ⟨i, Or.inl rfl⟩
    | some v => rw [hv] at h; cases h
  | roundRobin => rw [hb] at h; dsimp only at h; split at h <;> cases h
  | leastBusy res => rw [hb] at h; cases h
  | random => rw [hb] at h; cases h

theorem routesFrom_err {e : Entry} {w : World} : ∀ {rs : List (Nat × Route)} {st : RSt'}
    {acc : List (List Nat × Nat)} {ds : List Nat} {x : Err × List Nat},
    routesFrom e w rs st acc ds = some (.error x) → x.1.IsRoute
  | [], st, acc, ds, x, h => by simp [routesFrom] at h
  | (i, r) :: rest, st, acc, ds, x, h => by
    simp only [routesFrom] at h
    split at h
    · cases h
    · rename_i err h1
      simp only [Option.some.injEq, Except.error.injEq] at h
      subst h
      unfold routeOne at h1
      split at h1
      · split at h1
        · split at h1 <;> cases h1
        · cases h1
      · cases hd : routeDet i r e w st with
        | ok y => rw [hd] at h1; cases h1
        | error er =>
          rw [hd] at h1
          simp only [Except.map, Option.some.injEq, Except.error.injEq] at h1
          subst h1
          exact routeDet_err hd
    · exact routesFrom_err h

theorem routeOf_err {sys : Sys} {c : Cfg} {e : Entry} {ds : List Nat} {x : Err × List Nat}
    (h : routeOf sys c e ds = some (.error x)) : x.1.IsRoute := by
  unfold routeOf at h
  split at h
  · split at h
    · cases h
    · rename_i y hy; simp only [Option.some.injEq, Except.error.injEq] at h; subst h; exact routesFrom_err hy
    · cases h
  · cases h

/-- **Where a failing delivery's error comes from**: an error of the world (a time or service time
at or beyond `2^53`, a release of more units than held), a route decision, phase 1 or phase 2 (after
the route decision, which changes only liveness, keys and counters). -/
theorem deliver_error_form {sys : Sys} {mask : List Bool} {c : Cfg} {k : Nat} {wds : List Nat} {err : Err}
    (h : deliverAt sys mask c k wds = some (.error err)) :
    ∃ e, c.pending[k]? = some e ∧ (∀ x ∈ c.pending, e.time ≤ x.time) ∧
      (err.IsWorld ∨ err.IsRoute ∨ ∃ c1 e1, c.Frame c1 ∧ e1 = { e with routes := e1.routes } ∧
       ((∃ act, winners sys act (c1.popP (sys.active mask) sys.sig.machines k e1) e1 = .error err) ∨
        ∃ ws, phase2 sys (c1.popP (sys.active mask) sys.sig.machines k e1) e1 ws c1.machines = .error err)) := by
  unfold deliverAt deliverWith at h
  split at h
  · cases h
  · rename_i e he
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      refine ⟨e, he, hc.1, ?_⟩
      have later_err : ∀ {e : Entry} {i b : Nat} {er : Err}, later e i b = .error er → er.IsWorld := by
        intro e i b er hl
        unfold later at hl
        split at hl
        · cases hl; exact Or.inl rfl
        · cases hl
      split at h
      · split at h
        · cases h
        · rename_i x rest hro
          split at h
          · simp only [Option.some.injEq, Except.error.injEq] at h
            subst h
            exact Or.inr (Or.inl (routeOf_err hro))
          · cases h
        · rename_i c1 e1 wr hro
          split at h
          rotate_left
          · cases h
          obtain ⟨hfr, he1⟩ := routeOf_frame hro
          unfold deliverEvent at h
          simp only [] at h
          split at h
          · split at h <;> cases h
          · split at h
            · split at h
              · simp only [Option.some.injEq] at h
                split at h
                · rename_i er hl; cases h; exact Or.inl (later_err hl)
                · cases h
              · cases h
            · split at h
              · rename_i er hw
                split at h
                · cases h; exact Or.inr (Or.inr ⟨c1, e1, hfr, he1, Or.inl ⟨_, hw⟩⟩)
                · cases h
              · rename_i ws _
                split at h
                · rename_i er hr
                  split at h
                  · cases h; exact Or.inr (Or.inr ⟨c1, e1, hfr, he1, Or.inr ⟨ws, hr⟩⟩)
                  · cases h
                · rename_i ms bs hp
                  unfold settleFill at h
                  split at h
                  · simp only [Option.map_some, Option.some.injEq] at h
                    unfold duplicate at h
                    split at h
                    · rename_i er hfill
                      cases h
                      exact Or.inl (fill_err hfill (fun a ha => Or.inl (settleOut_ok _ _ _ _ _ (phase2_out_times hp _) a ha)))
                    · split at h
                      · cases h
                      · split at h
                        · rename_i er hl; cases h; exact Or.inl (later_err hl)
                        · cases h
                  · cases h
      · unfold worldFill at h
        split at h
        · simp only [Option.some.injEq] at h
          exact Or.inl (fill_err h (worldStep_ok _ _ _))
        · cases h
    · cases h

/-! ### Shape: every reachable configuration has the shape of the signature -/

/-- `vs` holds one value of each sort of `tys`, in order. -/
def VarsFit (tys : List Ty) (vs : List Val) : Prop :=
  vs.length = tys.length ∧
    ∀ (i : Nat) (h : i < vs.length) (h' : i < tys.length), vs[i].fits tys[i] = true

/-- Machine state `x` has the shape of machine `m`: a control state of `m`, and one value of the
declared sort per variable. -/
def Sig.MShaped (S : Sig) (m : Fin S.machines) (x : MState) : Prop :=
  x.ctrl < (S.states m).length ∧ VarsFit (S.vars m) x.vars

theorem varsFitb_sound : (ts : List Ty) → (vs : List Val) → varsFitb ts vs = true → VarsFit ts vs
  | [], [], _ => ⟨rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | τ :: ts, v :: vs, h => by
    simp only [varsFitb, Bool.and_eq_true] at h
    obtain ⟨hl, hi⟩ := varsFitb_sound ts vs h.2
    refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact h.1
    | succ i => exact hi i (by simpa using h1) (by simpa using h2)
  | [], _ :: _, h => by simp [varsFitb] at h
  | _ :: _, [], h => by simp [varsFitb] at h

/-- A list of machine states has the shape of the signature: one per machine, each shaped. -/
def Sig.Shaped (S : Sig) (ms : List MState) : Prop :=
  ms.length = S.machines ∧ ∀ (m : Fin S.machines) (x : MState), ms[m.val]? = some x → S.MShaped m x

/-- A configuration has the shape of its system's signature. -/
def Cfg.Shaped (sys : Sys) (c : Cfg) : Prop := sys.sig.Shaped c.machines

/-- The configuration of a state (the one before the failing step, for the error state) is
shaped. -/
def State.Shaped (sys : Sys) (s : State) : Prop := s.cfg.Shaped sys

/-- Deciding routes keeps the shape. -/
theorem Cfg.Frame.shaped {sys : Sys} {c c1 : Cfg} (hf : c.Frame c1) (hs : sys.sig.Shaped c.machines) :
    sys.sig.Shaped c1.machines := by
  refine ⟨hf.length.trans hs.1, fun m x hx => ?_⟩
  have hl : m.val < c.machines.length := by rw [← hf.length]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨y, hy⟩ : ∃ y, c.machines[m.val]? = some y := ⟨_, List.getElem?_eq_getElem hl⟩
  have hc := congrArg (fun l => l[m.val]?) hf.2
  simp only [List.getElem?_map, hx, hy, Option.map_some, Option.some.injEq, MState.core, Prod.mk.injEq] at hc
  have := hs.2 m y hy
  unfold Sig.MShaped at this ⊢
  rw [hc.1, hc.2]; exact this



/-- An act whose machine state, if it brings one, has the shape of its machine. -/
def Act.Fits (S : Sig) : Act → Prop
  | .inst (.restart m _ x) => ∀ j : Fin S.machines, j.val = m → S.MShaped j x
  | _ => True

theorem Sig.Shaped.setAt {S : Sig} {ms : List MState} (h : S.Shaped ms) {m : Nat} {x : MState}
    (hx : ∀ j : Fin S.machines, j.val = m → S.MShaped j x) : S.Shaped (ms.set m x) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun m' y hy => ?_⟩
  by_cases hm : m = m'.val
  · have hl : m < ms.length := by rw [h.1, hm]; exact m'.isLt
    rw [hm, List.getElem?_set_self (hm ▸ hl)] at hy
    cases hy
    exact hx m' hm.symm
  · rw [List.getElem?_set_ne hm] at hy
    exact h.2 m' y hy

theorem crashOne_shaped {S : Sig} {c c' : Cfg} {fi m : Nat} {r : Option Nat} {b : Bool}
    (h : c.crashOne fi m r = .ok (c', b)) (hs : S.Shaped c.machines) : S.Shaped c'.machines := by
  unfold Cfg.crashOne at h
  split at h
  · rename_i x hx
    have hfx : ∀ j : Fin S.machines, j.val = m → S.MShaped j { x with up := false, inc := x.inc + 1 } := by
      intro j hj; subst hj; exact hs.2 j x hx
    split at h
    · split at h
      · cases h; exact hs.setAt hfx
      · split at h
        · cases h
        · cases h; exact hs.setAt hfx
    · cases h; exact hs
  · cases h; exact hs

theorem crashAll_shaped {S : Sig} {fi : Nat} {r : Option Nat} : (ms : List Nat) → {c c' : Cfg} → {any b : Bool} →
    c.crashAll fi r ms any = .ok (c', b) → S.Shaped c.machines → S.Shaped c'.machines
  | [], c, c', any, b, h, hs => by
    simp only [Cfg.crashAll, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hs
  | m :: ms, c, c', any, b, h, hs => by
    simp only [Cfg.crashAll] at h
    split at h
    · cases h
    · rename_i c1 b1 h1
      exact crashAll_shaped ms h (crashOne_shaped h1 hs)

theorem instOp_shaped {S : Sig} {c c' : Cfg} {o : IOp} (h : c.instOp o = .ok c') (hs : S.Shaped c.machines)
    (hf : (Act.inst o).Fits S) : S.Shaped c'.machines := by
  cases o with
  | crash fi ms r n =>
    simp only [Cfg.instOp] at h
    split at h
    · cases h
    · rename_i c1 any h1
      have h1s := crashAll_shaped ms h1 hs
      split at h
      · split at h
        · cases h; exact h1s
        · cases h; exact h1s
      · cases h; exact h1s
  | restart m k x =>
    simp only [Cfg.instOp] at h
    split at h
    · split at h
      · cases h
        refine hs.setAt (fun j hj => ?_)
        have := hf j hj
        exact this
      · cases h; exact hs
    · cases h; exact hs

theorem fill_shaped {S : Sig} : {c c' : Cfg} → {acts : List Act} → {ds : List Nat} → fill c acts ds = .ok c' →
    S.Shaped c.machines → (∀ a ∈ acts, a.Fits S) → S.Shaped c'.machines
  | c, c', [], ds, h, hs, _ => by simp only [fill] at h; cases h; exact hs
  | c, c', .inst o :: as, ds, h, hs, ha => by
    simp only [fill] at h
    split at h
    · cases h
    · rename_i c1 h1
      exact fill_shaped h (instOp_shaped h1 hs (ha _ List.mem_cons_self)) (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .put e :: as, ds, h, hs, ha => by
    simp only [fill] at h
    exact fill_shaped h hs (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .prop l k ord _ m :: as, ds, h, hs, ha => by
    simp only [fill] at h
    split at h
    · cases h
    · refine fill_shaped h ?_ (fun a h' => ha a (List.mem_cons_of_mem _ h'))
      unfold Cfg.propagate; split <;> exact hs
  | c, c', .ins _ _ _ e :: as, ds, h, hs, ha => by
    simp only [fill] at h
    exact fill_shaped h hs (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .hole ri r dm waited num den :: as, ds, h, hs, ha => by
    simp only [fill] at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact fill_shaped h hs (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .rm ri rid :: as, ds, h, hs, ha => by
    simp only [fill] at h
    exact fill_shaped h hs (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .note _ :: as, ds, h, hs, ha => by
    simp only [fill] at h
    exact fill_shaped h hs (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .fail _ :: as, ds, h, hs, ha => by simp only [fill] at h; cases h

theorem fitsAt_sound {sys : Sys} {m : Nat} {x : MState} (h : sys.fitsAt m x = true) :
    ∀ j : Fin sys.sig.machines, j.val = m → sys.sig.MShaped j x := by
  intro j hj
  simp only [Sys.fitsAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨j', -, ⟨hj', hc⟩, hv⟩ := h
  have : j' = j := Fin.ext (hj'.trans hj.symm)
  subst this
  exact ⟨hc, varsFitb_sound _ _ hv⟩

/-- The machine state a world step brings back has the shape of its machine. -/
theorem worldStep_fits (sys : Sys) (c0 : Cfg) (e : Entry) : ∀ a ∈ (worldStep sys c0 e).2, a.Fits sys.sig := by
  intro a ha
  by_cases hi : a.isInst = true
  · have hm := worldStep_inst ha hi
    unfold Sys.instActs at hm
    revert hm
    repeat' split
    all_goals first
      | (intro hm; simp only [List.mem_singleton] at hm; subst hm; simp only [Act.Fits]
         exact fitsAt_sound ‹_›)
      | (intro hm; simp only [List.mem_singleton] at hm; subst hm; trivial)
      | simp
  · cases a <;> simp_all [Act.isInst, Act.Fits]

theorem at?_of_lt {β : Type} {l : List β} {i : Nat} (h : i < l.length) : at? l i = .ok l[i] := by
  simp [at?, List.getElem?_eq_getElem h]

theorem Sig.Shaped.get {S : Sig} {ms : List MState} (h : S.Shaped ms) (m : Fin S.machines) :
    ∃ x, ms[m.val]? = some x ∧ S.MShaped m x := by
  have hl : m.val < ms.length := by rw [h.1]; exact m.isLt
  exact ⟨ms[m.val], List.getElem?_eq_getElem hl, h.2 m _ (List.getElem?_eq_getElem hl)⟩

theorem Sig.Shaped.set {S : Sig} {ms : List MState} (h : S.Shaped ms) {m : Fin S.machines}
    {x : MState} (hx : S.MShaped m x) : S.Shaped (ms.set m.val x) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun m' y hy => ?_⟩
  by_cases hm : m.val = m'.val
  · have hl : m.val < ms.length := by rw [h.1]; exact m.isLt
    rw [← hm, List.getElem?_set_self hl] at hy
    cases hy
    have : m = m' := Fin.ext hm
    subst this; exact hx
  · rw [List.getElem?_set_ne hm] at hy
    exact h.2 m' y hy

theorem Val.check_fits {τ : Ty} {v x : Val} (h : Val.check τ v = .ok x) : x.fits τ = true := by
  unfold Val.check at h
  split at h
  · cases h; assumption
  · split at h <;> cases h

theorem Val.check_ne_shape (τ : Ty) (v : Val) : Val.check τ v ≠ .error .shape := by
  unfold Val.check
  split
  · intro h; cases h
  · split <;> intro h <;> cases h

theorem VarsFit.set {tys : List Ty} {vs : List Val} (h : VarsFit tys vs) {i : Nat}
    (hi : i < tys.length) {x : Val} (hx : x.fits tys[i] = true) : VarsFit tys (vs.set i x) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun j hj hj' => ?_⟩
  by_cases hij : i = j
  · subst hij; simp [hx]
  · rw [List.getElem_set_ne hij]
    exact h.2 j (by rw [List.length_set] at hj; exact hj) hj'

/-- Effects keep the machine's variables of their declared sorts. -/
theorem runEffects_fit {S : Sig} {me : Fin S.machines} {c : Cfg} {e : Entry} :
    (effs : List (Effect S me)) → (own : MState) → (r : MState × Out) →
    VarsFit (S.vars me) own.vars → runEffects c e effs own = .ok r → VarsFit (S.vars me) r.1.vars
  | [], own, r, hf, h => by simp only [runEffects] at h; cases h; exact hf
  | .set v rhs :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i x hx
        split at h
        · refine runEffects_fit rest _ r ?_ h
          have hfx := Val.check_fits hx
          rw [List.get_eq_getElem] at hfx
          exact hf.set v.isLt hfx
        · cases h
  | .emit ev after pl :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i st outs tn hr
          cases h
          exact runEffects_fit rest own (st, outs, tn) hf hr
  | .timer n after ev pl :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i st outs tn hr
          cases h
          exact runEffects_fit rest own (st, outs, tn) hf hr
  | .cancel n :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · rename_i st outs tn hr
      cases h
      exact runEffects_fit rest own (st, outs, tn) hf hr
  | .reply ev after pl :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i st outs tn hr
            cases h
            exact runEffects_fit rest own (st, outs, tn) hf hr
  | .request _ _ _ _ _ _ _ _ pl :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i st outs tn hr
        cases h
        exact runEffects_fit rest own (st, outs, tn) hf hr
  | .release _ _ _ :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · rename_i st outs tn hr
      cases h
      exact runEffects_fit rest own (st, outs, tn) hf hr
  | .send _ _ _ _ _ _ _ :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i st outs tn hr
            cases h
            exact runEffects_fit rest own (st, outs, tn) hf hr

/-- Firing a winner keeps its machine shaped. -/
theorem fireOne_shaped {sys : Sys} {c : Cfg} {e : Entry} {w : Winner sys} {own : MState}
    {r : MState × Out} (hs : sys.sig.MShaped w.mach own) (h : fireOne sys c e w own = .ok r) :
    sys.sig.MShaped w.mach r.1 := by
  simp only [fireOne] at h
  split at h
  · cases h
  · rename_i st outs hr
    cases h
    exact ⟨((sys.trans w.mach).get w.idx).dst.isLt, runEffects_fit _ own (st, outs) hs.2 hr⟩

/-- Phase 2 keeps the machines shaped. -/
theorem phase2_shaped {sys : Sys} {c : Cfg} {e : Entry} :
    (ws : List (Winner sys)) → (ms : List MState) → (r : List MState × Emitted) →
    sys.sig.Shaped ms → phase2 sys c e ws ms = .ok r → sys.sig.Shaped r.1
  | [], ms, r, hs, h => by simp only [phase2] at h; cases h; exact hs
  | w :: ws, ms, r, hs, h => by
    simp only [phase2] at h
    split at h
    · cases h
    · rename_i own ho
      split at h
      · cases h
      · rename_i st out hf
        split at h
        · cases h
        · rename_i ms' outs hr
          cases h
          have hown := hs.2 w.mach own ho
          exact phase2_shaped ws _ (ms', outs) (hs.set (fireOne_shaped (r := (st, out)) hown hf)) hr

/-- A successful delivery keeps the configuration shaped. -/
theorem deliver_shaped {sys : Sys} {mask : List Bool} {c c' : Cfg} {k : Nat} {wds : List Nat}
    (hs : c.Shaped sys) (h : deliverAt sys mask c k wds = some (.ok c')) : c'.Shaped sys := by
  obtain ⟨e, c1, e1, wr, _, _, hfr, _, hf⟩ := deliver_ok_form h
  have hs1 : c1.Shaped sys := hfr.shaped hs
  rcases hf with (rfl | ⟨_, _, _, _, rfl⟩ | ⟨ws, ms, bs, c2, hp, hfill, rfl | ⟨_, _, _, _, rfl⟩⟩) | hw
  · exact hs1
  · exact hs1
  · have := (fill_frame (noInst_of_ok (settleOut_ok _ _ _ _ _ (phase2_out_times hp _))) hfill).1
    unfold Cfg.Shaped; rw [this]; exact phase2_shaped ws c1.machines (ms, bs) hs1 hp
  · have := (fill_frame (noInst_of_ok (settleOut_ok _ _ _ _ _ (phase2_out_times hp _))) hfill).1
    unfold Cfg.Shaped; simp only [Cfg.enq]; rw [this]; exact phase2_shaped ws c1.machines (ms, bs) hs1 hp
  · exact fill_shaped hw hs (worldStep_fits _ _ _)

/-- **Shape is invariant.** From a shaped initial configuration, every reachable state is shaped:
each machine has a control state of its own and one value of the declared sort per variable. -/
theorem shaped_invariant (sys : Sys) (h : sys.init.Shaped sys) :
    (Sys.lts sys).Invariant (fun s => s.Shaped sys) := by
  refine LTS.safe_of_inductive (I := fun s => s.Shaped sys) ⟨?_, ?_⟩ (fun _ h => h)
  · intro s hs
    obtain ⟨mask, _, rfl⟩ := hs
    exact h
  · intro s l t hs hst
    cases s with
    | err m c => exact absurd hst id
    | run m c =>
      obtain ⟨k, hst'⟩ := step_deliverAt (show Step sys m c l t from hst)
      cases hd : deliverAt (sys.resolve l.draws) m c k l.wdraws with
      | none => rw [hd] at hst'; cases hst'
      | some r =>
        rw [hd] at hst'
        cases r with
        | error err => cases hst'; exact hs
        | ok c' => cases hst'; exact deliver_shaped (sys := sys.resolve l.draws) hs hd

/-! ### From a shaped configuration no step fails with `shape` -/

theorem checked_ne_shape (τ : ATy) (a b r : Int) : checked τ a b r ≠ .error .shape := by
  unfold checked
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · split <;> intro h <;> cases h

/-- An untyped rational result fails only with `operand` or `overflow`. -/
theorem ratChecked_ne {a b r : Rat} {e : Err} (h1 : e ≠ .operand) (h2 : e ≠ .overflow) :
    ratChecked a b r ≠ .error e := by
  unfold ratChecked
  split
  · intro h; cases h; exact h1 rfl
  · split
    · intro h; cases h; exact h1 rfl
    · split
      · intro h; cases h
      · intro h; cases h; exact h2 rfl

/-- Untyped rational arithmetic fails only with `operand`, `overflow` or `divZero`. -/
theorem ratApply_ne {op : AOp} {a b : Rat} {e : Err} (h1 : e ≠ .operand) (h2 : e ≠ .overflow)
    (h3 : e ≠ .divZero) : ratApply op a b ≠ .error e := by
  cases op <;> simp only [ratApply]
  all_goals first
    | exact ratChecked_ne h1 h2
    | (split
       · intro h; cases h; exact h3 rfl
       · exact ratChecked_ne h1 h2)

theorem AOp.apply_ne_shape (op : AOp) (τ : ATy) (a b : Int) : op.apply τ a b ≠ .error .shape := by
  cases op <;> simp only [AOp.apply]
  · exact checked_ne_shape _ _ _ _
  · exact checked_ne_shape _ _ _ _
  · exact checked_ne_shape _ _ _ _
  · split
    · intro h; cases h
    · split
      · split
        · exact checked_ne_shape _ _ _ _
        · exact ratChecked_ne (by decide) (by decide)
      · exact checked_ne_shape _ _ _ _
  · split
    · intro h; cases h
    · exact checked_ne_shape _ _ _ _

theorem arithVals_ne_shape (op : AOp) (τ : ATy) (x y : Val) : arithVals op τ x y ≠ .error .shape := by
  unfold arithVals
  split
  · exact AOp.apply_ne_shape _ _ _ _
  · split
    · split
      · exact ratApply_ne (by decide) (by decide) (by decide)
      · intro h; cases h
    · intro h; cases h

theorem UOp.apply_ne_shape (op : UOp) (v : Val) : op.apply v ≠ .error .shape := by
  unfold UOp.apply
  split
  · exact checked_ne_shape _ _ _ _
  · exact ratChecked_ne (by decide) (by decide)
  all_goals (intro h; cases h)

theorem BOp.apply_ne_shape (op : BOp) (v w : Val) : op.apply v w ≠ .error .shape := by
  unfold BOp.apply
  split
  · exact arithVals_ne_shape _ _ _ _
  all_goals (repeat' split)
  all_goals (intro h; cases h)

theorem ne_shape_of {α β : Type} {x : Except Err α} {err : Err} (hx : x ≠ .error .shape)
    (h : x = .error err) : (Except.error err : Except Err β) ≠ .error .shape := by
  intro h'; injection h' with h'; subst h'; exact hx h

/-- What evaluation needs to read no state past its end: the snapshot is shaped, and the own
machine has one value per declared variable. -/
def Ctx.Shaped (S : Sig) (me : Fin S.machines) (cx : Ctx) : Prop :=
  S.Shaped cx.snap ∧ cx.own.vars.length = (S.vars me).length

theorem countIn_ne_shape {S : Sig} {snap : List MState} (hs : S.Shaped snap) (name : String) :
    (g : List (Fin S.machines)) → countIn S snap name g ≠ .error .shape
  | [] => by simp [countIn]
  | m :: g => by
    obtain ⟨x, hx, hxs⟩ := hs.get m
    have hl : m.val < snap.length := by rw [hs.1]; exact m.isLt
    have hxe : snap[m.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    simp only [countIn, at?_of_lt hl, hxe, at?_of_lt hxs.1]
    have ih := countIn_ne_shape hs name g
    cases h : countIn S snap name g with
    | error e => intro h'; injection h' with h'; subst h'; exact ih h
    | ok k => simp

theorem intsIn_ne_shape {S : Sig} {snap : List MState} (hs : S.Shaped snap) :
    (g : List ((m : Fin S.machines) × Fin (S.vars m).length)) → intsIn snap g ≠ .error .shape
  | [] => by simp [intsIn]
  | p :: g => by
    obtain ⟨x, hx, hxs⟩ := hs.get p.1
    have hl : p.1.val < snap.length := by rw [hs.1]; exact p.1.isLt
    have hxe : snap[p.1.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    have hv : p.2.val < x.vars.length := by rw [hxs.2.1]; exact p.2.isLt
    simp only [intsIn, at?_of_lt hl, hxe, at?_of_lt hv]
    have ih := intsIn_ne_shape hs g
    cases h0 : (x.vars[p.2.val]).num? with
    | none => intro h'; cases h'
    | some n =>
      cases h : intsIn snap g with
      | error e => simp only []; intro h'; injection h' with h'; subst h'; exact ih h
      | ok ns => simp

theorem oneIn_ne_shape {S : Sig} {snap : List MState} (hs : S.Shaped snap) :
    (g : List ((m : Fin S.machines) × Option (Fin (S.vars m).length))) → oneIn S snap g ≠ .error .shape
  | [] => by simp [oneIn]
  | p :: g => by
    obtain ⟨x, hx, hxs⟩ := hs.get p.1
    have hl : p.1.val < snap.length := by rw [hs.1]; exact p.1.isLt
    have hxe : snap[p.1.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    have ih := oneIn_ne_shape hs g
    have hv : ∃ v, oneAt S p.1 x p.2 = .ok v := by
      cases hp : p.2 with
      | some v =>
        have hv : v.val < x.vars.length := by rw [hxs.2.1]; exact v.isLt
        exact ⟨x.vars[v.val], by simp only [oneAt, at?_of_lt hv]⟩
      | none => exact ⟨.str ((S.states p.1)[x.ctrl]'hxs.1), by simp only [oneAt, at?_of_lt hxs.1]⟩
    obtain ⟨v, hv⟩ := hv
    simp only [oneIn, at?_of_lt hl, hxe, hv]
    cases h : oneIn S snap g with
    | error e => simp only []; intro h'; injection h' with h'; subst h'; exact ih h
    | ok ns => simp

theorem AggOp.apply_ne_shape (op : AggOp) (vs : List Val) : op.apply vs ≠ .error .shape := by
  unfold AggOp.apply
  split
  · rename_i ns _
    cases op <;> cases ns <;> simp only [AggOp.applyInt] <;>
      first | exact Val.check_ne_shape _ _ | (intro h; cases h)
  · generalize vs.filterMap Val.num? = ns
    cases op <;> cases ns <;> simp only [AggOp.applyRat] <;>
      first | exact Val.check_ne_shape _ _ | (intro h; cases h)

theorem Ref.eval_ne_shape {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Shaped S me) :
    (r : Ref S me) → r.eval cx ≠ .error .shape
  | .own v => by
    simp only [Ref.eval]
    rw [at?_of_lt (by rw [hcx.2]; exact v.isLt)]
    intro h; cases h
  | .other m v => by
    obtain ⟨x, hx, hxs⟩ := hcx.1.get m
    have hl : m.val < cx.snap.length := by rw [hcx.1.1]; exact m.isLt
    have hxe : cx.snap[m.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    simp only [Ref.eval, at?_of_lt hl, hxe]
    rw [at?_of_lt (by rw [hxs.2.1]; exact v.isLt)]
    intro h; cases h
  | .state m => by
    obtain ⟨x, hx, hxs⟩ := hcx.1.get m
    have hl : m.val < cx.snap.length := by rw [hcx.1.1]; exact m.isLt
    have hxe : cx.snap[m.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    simp only [Ref.eval, at?_of_lt hl, hxe, at?_of_lt hxs.1]
    intro h; cases h
  | .field f τ => by
    simp only [Ref.eval]
    split
    · intro h; cases h
    · split <;> intro h <;> cases h
  | .time => by simp [Ref.eval]
  | .count g name => by
    simp only [Ref.eval]
    cases h : countIn S cx.snap name g with
    | ok k => simp
    | error e =>
      simp only []; intro h'; injection h' with h'; subst h'; exact countIn_ne_shape hcx.1 name g h
  | .agg op g => by
    simp only [Ref.eval]
    cases h : intsIn cx.snap g with
    | ok ns => exact AggOp.apply_ne_shape op ns
    | error e =>
      simp only []; intro h'; injection h' with h'; subst h'; exact intsIn_ne_shape hcx.1 g h
  | .absent _ => by simp [Ref.eval]
  | .res r q => by
    simp only [Ref.eval]
    split
    · exact Val.check_ne_shape _ _
    · intro h; cases h
  | .one g _ => by
    have := oneIn_ne_shape hcx.1 g
    simp only [Ref.eval]
    split
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · rename_i e he; intro h; injection h with h; subst h; exact this he
  | .uniq g => by
    have := oneIn_ne_shape hcx.1 g
    simp only [Ref.eval]
    split
    · intro h; cases h
    · intro h; cases h
    · rename_i e he; intro h; injection h with h; subst h; exact this he
  | .key τ => by
    simp only [Ref.eval]
    repeat' split
    all_goals intro h; cases h

theorem Expr.eval_ne_shape {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Shaped S me) :
    (x : Expr S me) → x.eval cx ≠ .error .shape
  | .val v => by simp [Expr.eval]
  | .ref r => by simp only [Expr.eval]; exact Ref.eval_ne_shape hcx r
  | .un op a => by
    have iha := Expr.eval_ne_shape hcx a
    simp only [Expr.eval]
    split
    · exact UOp.apply_ne_shape _ _
    · rename_i err hr; exact ne_shape_of (iha) hr
  | .bin op a b => by
    have iha := Expr.eval_ne_shape hcx a
    have ihb := Expr.eval_ne_shape hcx b
    cases op <;> simp only [Expr.eval]
    all_goals
      repeat' split
      all_goals first
        | exact BOp.apply_ne_shape _ _ _
        | (intro h; injection h with h; subst h; first | exact iha ‹_› | exact ihb ‹_›)
        | (intro h; cases h)

theorem evalPayload_ne_shape {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Shaped S me) :
    (pl : List (Nat × Expr S me)) → evalPayload cx pl ≠ .error .shape
  | [] => by simp [evalPayload]
  | (f, x) :: rest => by
    simp only [evalPayload]
    split
    · rename_i err hr; exact ne_shape_of (Expr.eval_ne_shape hcx x) hr
    · split
      · rename_i err hr; exact ne_shape_of (evalPayload_ne_shape hcx rest) hr
      · intro h; cases h

theorem sizeOfVal_err {chk : Bool} {ev : Nat} {v : Val} {err : Err} {n : Nat}
    (h : sizeOfVal chk ev v = .error err) : err = .size ev v := by
  unfold sizeOfVal at h
  split at h
  · split at h <;> cases h; rfl
  · cases h; rfl

theorem sizeOfE_ne_shape {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Shaped S me) (ev : Nat)
    (chk : Bool) : (sz : Option (Expr S me)) → sizeOfE cx ev chk sz ≠ .error .shape
  | none => by simp [sizeOfE]
  | some x => by
    simp only [sizeOfE]
    split
    · rename_i err hr; exact ne_shape_of (Expr.eval_ne_shape hcx x) hr
    · intro h; cases sizeOfVal_err (n := 0) h

theorem delayVal_err {name scale : Nat} {v : Val} {err : Err} (h : delayVal name scale v = .error err) :
    err = .delay name v ∨ err = .delayBound name := by
  unfold delayVal at h
  split at h
  · split at h
    · split at h
      · cases h
      · cases h; exact .inr rfl
    · cases h; exact .inl rfl
  · cases h; exact .inl rfl

theorem Delay.eval_ne_shape {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Shaped S me) (name : Nat) :
    (d : Delay S me) → d.eval cx name ≠ .error .shape
  | .fixed _ => by simp [Delay.eval]
  | .expr x _ => by
    simp only [Delay.eval]
    split
    · rename_i err hr; exact ne_shape_of (Expr.eval_ne_shape hcx x) hr
    · intro h; rcases delayVal_err h with h | h <;> cases h

theorem replyTo_err {rep : Bool} {e : Entry} {err : Err} (h : replyTo rep e = .error err) :
    err = .noRequester := by
  unfold replyTo at h
  split at h
  · split at h <;> cases h; rfl
  · cases h

theorem runEffects_ne_shape {S : Sig} {me : Fin S.machines} {c : Cfg} {e : Entry}
    (hsnap : S.Shaped c.machines) :
    (effs : List (Effect S me)) → (own : MState) → own.vars.length = (S.vars me).length →
    runEffects c e effs own ≠ .error .shape
  | [], own, _ => by simp [runEffects]
  | .set v rhs :: rest, own, hl => by
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_shape_of (Expr.eval_ne_shape ⟨hsnap, hl⟩ rhs) hr
    · split
      · rename_i err hr; exact ne_shape_of (Val.check_ne_shape _ _) hr
      · have hv : v.val < own.vars.length := by rw [hl]; exact v.isLt
        simp only [hv, ↓reduceIte]
        exact runEffects_ne_shape hsnap rest _ (by simp only [List.length_set]; exact hl)
  | .emit ev after pl :: rest, own, hl => by
    simp only [runEffects]
    split
    · intro h; cases h
    · split
      · rename_i err hr; exact ne_shape_of (evalPayload_ne_shape ⟨hsnap, hl⟩ pl) hr
      · split
        · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
        · intro h; cases h
  | .timer n after ev pl :: rest, own, hl => by
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_shape_of (Delay.eval_ne_shape ⟨hsnap, hl⟩ n after) hr
    split
    · intro h; cases h
    · split
      · rename_i err hr; exact ne_shape_of (evalPayload_ne_shape ⟨hsnap, hl⟩ pl) hr
      · split
        · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
        · intro h; cases h
  | .cancel n :: rest, own, hl => by
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
    · intro h; cases h
  | .reply ev after pl :: rest, own, hl => by
    simp only [runEffects]
    split
    · intro h; cases h
    · split
      · rename_i err hr; exact ne_shape_of (evalPayload_ne_shape ⟨hsnap, hl⟩ pl) hr
      · split
        · intro h; cases h
        · split
          · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
          · intro h; cases h
  | .request _ _ _ _ _ _ _ _ pl :: rest, own, hl => by
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_shape_of (evalPayload_ne_shape ⟨hsnap, hl⟩ pl) hr
    · split
      · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
      · intro h; cases h
  | .release _ _ _ :: rest, own, hl => by
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
    · intro h; cases h
  | .send ev _ _ _ sz chk pl :: rest, own, hl => by
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_shape_of (sizeOfE_ne_shape ⟨hsnap, hl⟩ ev chk sz) hr
    · split
      · rename_i err hr; exact ne_shape_of (evalPayload_ne_shape ⟨hsnap, hl⟩ pl) hr
      · split
        · rename_i err hr; intro h; injection h with h; subst h; cases replyTo_err hr
        · split
          · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
          · intro h; cases h

theorem fireOne_ne_shape {sys : Sys} {c : Cfg} {e : Entry} {w : Winner sys} {own : MState}
    (hsnap : sys.sig.Shaped c.machines) (hl : own.vars.length = (sys.sig.vars w.mach).length) :
    fireOne sys c e w own ≠ .error .shape := by
  simp only [fireOne]
  split
  · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap _ own hl) hr
  · intro h; cases h

theorem phase2_ne_shape {sys : Sys} {c : Cfg} {e : Entry} (hsnap : sys.sig.Shaped c.machines) :
    (ws : List (Winner sys)) → (ms : List MState) → sys.sig.Shaped ms →
    phase2 sys c e ws ms ≠ .error .shape
  | [], ms, _ => by simp [phase2]
  | w :: ws, ms, hs => by
    obtain ⟨own, ho, hown⟩ := hs.get w.mach
    simp only [phase2, ho]
    split
    · rename_i err hr; exact ne_shape_of (fireOne_ne_shape hsnap hown.2.1) hr
    · rename_i st out hf
      split
      · rename_i err hr
        exact ne_shape_of (phase2_ne_shape hsnap ws _ (hs.set (fireOne_shaped (r := (st, out)) hown hf))) hr
      · intro h; cases h

theorem scan_ne_shape {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    {m : Fin sys.sig.machines} {own : MState}
    (hsnap : sys.sig.Shaped c.machines) (hl : own.vars.length = (sys.sig.vars m).length) :
    (is : List (Fin (sys.trans m).length)) → scan sys act c e m own is ≠ .error .shape
  | [] => by simp [scan]
  | i :: is => by
    have ih := scan_ne_shape (act := act) (e := e) hsnap hl is
    simp only [scan]
    split
    · split
      · exact ih
      · split
        · split
          · exact ih
          · intro h; cases h
        · exact ih
        · intro h; cases h
        · rename_i err hr; exact ne_shape_of (Expr.eval_ne_shape ⟨hsnap, hl⟩ _) hr
    · exact ih

theorem winnersOf_ne_shape {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    (hsnap : sys.sig.Shaped c.machines) :
    (ms : List (Fin sys.sig.machines)) → winnersOf sys act c e ms ≠ .error .shape
  | [] => by simp [winnersOf]
  | m :: ms => by
    obtain ⟨own, ho, hown⟩ := hsnap.get m
    have hl : m.val < c.machines.length := by rw [hsnap.1]; exact m.isLt
    have hoe : c.machines[m.val] = own := by
      rw [List.getElem?_eq_getElem hl] at ho; exact Option.some.inj ho
    simp only [winnersOf, choose, at?_of_lt hl, hoe]
    split
    · rename_i err hr
      split at hr
      · rename_i err' hr'; cases hr; exact ne_shape_of (scan_ne_shape hsnap hown.2.1 _) hr'
      · cases hr
      · cases hr
    · split
      · rename_i err hr; exact ne_shape_of (winnersOf_ne_shape hsnap ms) hr
      · intro h; cases h

theorem winners_ne_shape {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    (hsnap : sys.sig.Shaped c.machines) : winners sys act c e ≠ .error .shape :=
  winnersOf_ne_shape hsnap _

/-- **No step from a shaped configuration fails with `shape`.** -/
theorem deliver_ne_shape {sys : Sys} {mask : List Bool} {c : Cfg} (hs : c.Shaped sys) (k : Nat)
    (wds : List Nat) : deliverAt sys mask c k wds ≠ some (.error .shape) := by
  intro h
  obtain ⟨e, _, _, hf⟩ := deliver_error_form h
  rcases hf with hf | ⟨_, hr | hr⟩ | ⟨c1, e1, hfr, _, ⟨act, hw⟩ | ⟨ws, hp⟩⟩
  · exact hf.ne_shape rfl
  · cases hr
  · cases hr
  · exact winners_ne_shape (c := c1.popP (sys.active mask) sys.sig.machines k e1) (hfr.shaped hs) hw
  · exact phase2_ne_shape (c := c1.popP (sys.active mask) sys.sig.machines k e1) (hfr.shaped hs) ws c1.machines (hfr.shaped hs) hp

/-- The initial configuration under every mask has the machines of `sys.init`. -/
theorem initCfg_machines (sys : Sys) (mask : List Bool) : (sys.initCfg mask).machines = sys.init.machines :=
  rfl

/-- **`shape` is unreachable from a shaped initial configuration**: no step from a reachable
configuration fails with `shape`. -/
theorem shape_unreachable (sys : Sys) (h : sys.init.Shaped sys) {m : List Bool} {c : Cfg}
    (hr : (Sys.lts sys).Reach (.run m c)) (l : Label) : deliver sys m c l ≠ some (.error .shape) := by
  intro hd
  unfold deliver at hd
  split at hd
  · split at hd
    · cases hd
    · exact deliver_ne_shape (sys := sys.resolve l.draws) (shaped_invariant sys h _ hr) _ _ hd
  · cases hd

/-! ### The static sort of an expression is sound for evaluation -/

/-- What evaluation needs for values to fit their static sorts: the snapshot is shaped, the own
variables hold values of their declared sorts, and the time is within `maxSafe` (the sort of
`.time`; the bound on time is M2.2's). -/
def Ctx.Typed (S : Sig) (me : Fin S.machines) (cx : Ctx) : Prop :=
  S.Shaped cx.snap ∧ VarsFit (S.vars me) cx.own.vars ∧ (cx.time : Int) ≤ maxSafe

theorem checked_fits {τ : ATy} {a b r : Int} {v : Val} (h : checked τ a b r = .ok v) :
    v.fits τ.ty = true := by
  unfold checked at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hr
        cases h
        rw [ATy.holds_eq] at hr
        cases τ <;> exact hr
      · cases h

/-- A rational in the range of untyped numbers is a value of their sort. -/
theorem Val.ofRat_fits {r : Rat} (h : inSafe r = true) : (Val.ofRat r).fits Ty.num = true := by
  unfold Val.ofRat
  split
  · rename_i hd
    have hr : (r.num : Rat) = r := Rat.ext rfl (id (Eq.symm hd))
    simp only [inSafe, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Val.fits, Bool.and_eq_true, decide_eq_true_eq]
    rw [← hr] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : ((-maxSafe : Int) : Rat) ≤ (r.num : Rat) := by rw [Rat.intCast_neg]; exact h1
    exact ⟨Rat.intCast_le_intCast.mp h1', Rat.intCast_le_intCast.mp h2⟩
  · simpa [Val.fits] using h

theorem ratChecked_fits {a b r : Rat} {v : Val} (h : ratChecked a b r = .ok v) :
    v.fits Ty.num = true := by
  unfold ratChecked at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hr; cases h; exact Val.ofRat_fits hr
      · cases h

theorem ratApply_fits {op : AOp} {a b : Rat} {v : Val} (h : ratApply op a b = .ok v) :
    v.fits Ty.num = true := by
  cases op <;> simp only [ratApply] at h
  all_goals first
    | exact ratChecked_fits h
    | (split at h
       · cases h
       · exact ratChecked_fits h)

theorem AOp.apply_fits {op : AOp} {τ : ATy} {a b : Int} {v : Val} (h : op.apply τ a b = .ok v) :
    v.fits τ.ty = true := by
  cases op <;> simp only [AOp.apply] at h
  all_goals
    repeat' split at h
    all_goals first
      | exact checked_fits h
      | exact ratChecked_fits h
      | cases h

theorem UOp.apply_neg_fits {σ : ATy} {w v : Val} (h : UOp.apply (.neg σ) w = .ok v) :
    v.fits σ.ty = true := by
  cases w
  all_goals (cases σ <;> simp only [UOp.apply] at h)
  all_goals first
    | exact checked_fits h
    | exact ratChecked_fits h
    | cases h

theorem UOp.apply_not_fits {w v : Val} (h : UOp.apply .not w = .ok v) : v.fits .bool = true := by
  cases w <;> simp only [UOp.apply] at h
  all_goals first
    | (cases h; rfl)
    | cases h

theorem BOp.apply_arith_fits {op : AOp} {σ : ATy} {x y v : Val}
    (h : BOp.apply (.arith op σ) x y = .ok v) : v.fits σ.ty = true := by
  simp only [BOp.apply] at h
  unfold arithVals at h
  split at h
  · exact AOp.apply_fits h
  · split at h
    · revert h
      cases σ <;> intro h
      · exact ratApply_fits h
      · cases h
    · cases h

theorem BOp.apply_concat_fits {x y v : Val} (h : BOp.apply .concat x y = .ok v) : v.fits .str = true := by
  cases x <;> cases y <;> simp only [BOp.apply, Val.num?] at h
  all_goals first
    | (cases h; rfl)
    | cases h

theorem Val.str_of_fits {v : Val} (h : v.fits .str = true) : ∃ s, v = .str s := by
  cases v <;> simp_all [Val.fits]

theorem BOp.apply_bool_fits {op : BOp} (hop : ∀ o σ, op ≠ .arith o σ) (hc : op ≠ .concat) {x y v : Val}
    (h : BOp.apply op x y = .ok v) : v.fits .bool = true := by
  cases op
  · exact absurd rfl (hop _ _)
  case concat => exact absurd rfl hc
  all_goals
    cases x <;> cases y <;> simp only [BOp.apply] at h
    all_goals
      (try split at h)
      all_goals first
        | (cases h; rfl)
        | cases h

theorem at?_eq_ok {β : Type} {l : List β} {i : Nat} {x : β} (h : at? l i = .ok x) :
    ∃ hi : i < l.length, l[i] = x := by
  unfold at? at h
  split at h
  · rename_i y hy
    cases h
    obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp hy
    exact ⟨hi, hx⟩
  · cases h

theorem countIn_le {S : Sig} {snap : List MState} {name : String} :
    (g : List (Fin S.machines)) → {k : Nat} → countIn S snap name g = .ok k → k ≤ g.length
  | [], k, h => by simp only [countIn, Except.ok.injEq] at h; subst h; exact Nat.le_refl _
  | m :: g, k, h => by
    simp only [countIn] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i k' hk
          have := countIn_le g hk
          simp only [Except.ok.injEq] at h
          subst h
          simp only [List.length_cons]
          split <;> omega

theorem AggOp.apply_fits {op : AggOp} {vs : List Val} {v : Val} (h : op.apply vs = .ok v) :
    v.fits Ty.num = true := by
  unfold AggOp.apply at h
  split at h
  · rename_i ns _
    cases op <;> cases ns <;> simp only [AggOp.applyInt] at h <;>
      first | exact Val.check_fits h | cases h
  · generalize vs.filterMap Val.num? = ns at h
    cases op <;> cases ns <;> simp only [AggOp.applyRat] at h <;>
      first | exact Val.check_fits h | cases h

theorem oneIn_fits {S : Sig} {snap : List MState} (hs : S.Shaped snap) {τ : Ty} :
    (g : List ((m : Fin S.machines) × Option (Fin (S.vars m).length))) →
    g.all (fun p => match p.2 with
      | some v => (S.vars p.1).get v == τ
      | none => τ == .str) = true →
    {vs : List Val} → oneIn S snap g = .ok vs → ∀ v ∈ vs, v.fits τ = true
  | [], _, vs, h => by
    simp only [oneIn, Except.ok.injEq] at h; subst h; intro v hv; cases hv
  | p :: g, hg, vs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hg
    obtain ⟨x, hx, hxs⟩ := hs.get p.1
    have hl : p.1.val < snap.length := by rw [hs.1]; exact p.1.isLt
    have hxe : snap[p.1.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    have hw : ∀ w, oneAt S p.1 x p.2 = .ok w → w.fits τ = true := by
      intro w hw
      have hg1 := hg.1
      cases hp : p.2 with
      | some i =>
        rw [hp] at hw hg1
        simp only [beq_iff_eq] at hg1
        have hi : i.val < x.vars.length := by rw [hxs.2.1]; exact i.isLt
        simp only [oneAt, at?_of_lt hi, Except.ok.injEq] at hw
        subst hw
        have := hxs.2.2 i.val hi i.isLt
        rw [← List.get_eq_getElem (l := S.vars p.1) (i := i)] at this
        rw [← hg1]; exact this
      | none =>
        rw [hp] at hw hg1
        simp only [beq_iff_eq] at hg1
        subst hg1
        simp only [oneAt, at?_of_lt hxs.1, Except.ok.injEq] at hw
        subst hw; rfl
    simp only [oneIn, at?_of_lt hl, hxe] at h
    split at h
    · cases h
    · rename_i w hw'
      split at h
      · cases h
      · rename_i ws hws
        simp only [Except.ok.injEq] at h
        subst h
        intro v hv
        split at hv
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact hw _ hw'
          · exact oneIn_fits hs g hg.2 hws v hv
        · exact oneIn_fits hs g hg.2 hws v hv

theorem Ref.eval_fits {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me)
    {τ : Ty} {v : Val} : (r : Ref S me) → r.ty? = some τ → r.eval cx = .ok v → v.fits τ = true
  | .own i, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    obtain ⟨hi, hx⟩ := at?_eq_ok h
    subst hx
    rw [List.get_eq_getElem]
    exact hcx.2.1.2 i.val hi i.isLt
  | .other m i, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    split at h
    · rename_i x hx
      obtain ⟨hm, hxe⟩ := at?_eq_ok hx
      have hxs := hcx.1.2 m x (by rw [List.getElem?_eq_getElem hm, hxe])
      obtain ⟨hi, hv⟩ := at?_eq_ok h
      subst hv
      rw [List.get_eq_getElem]
      exact hxs.2.2 i.val hi i.isLt
    · cases h
  | .state m, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    repeat' split at h
    all_goals first
      | (cases h; rfl)
      | cases h
  | .field f σ, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    split at h
    · cases h
    · split at h
      · cases h; assumption
      · cases h
  | .time, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval, Except.ok.injEq] at h
    subst h
    simp only [Val.fits, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Int.natCast_nonneg _, hcx.2.2⟩
  | .count g name, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    split at h
    · rename_i k hk
      cases h
      have := countIn_le g hk
      simp only [Val.fits, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · cases h
  | .agg op g, hty, h => by
    simp only [Ref.ty?] at hty
    split at hty
    · cases hty
      simp only [Ref.eval] at h
      split at h
      · exact AggOp.apply_fits h
      · cases h
    · cases hty
  | .absent _, _, h => by simp [Ref.eval] at h
  | .res r q, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    split at h
    · exact Val.check_fits h
    · cases h
  | .one g σ, hty, h => by
    simp only [Ref.ty?] at hty
    split at hty
    · rename_i hg
      cases hty
      simp only [Ref.eval] at h
      split at h
      all_goals first
        | (cases h; done)
        | (rename_i w hw; cases h; exact oneIn_fits hcx.1 g hg hw _ (List.mem_singleton_self _))
    · cases hty
  | .uniq g, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    split at h <;> first | (cases h; rfl) | cases h
  | .key σ, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h

/-- **The static sort of an expression is sound for evaluation.** In a typed context, when
`Expr.ty?` gives an expression a sort, every value it evaluates to fits that sort: it is of that
sort, and an integer lies within the sort's range (an integer literal has the one-point range of its
value; an arithmetic node, the range of its arithmetic sort). -/
theorem Expr.eval_fits {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) :
    (x : Expr S me) → {τ : Ty} → {v : Val} → x.ty? = some τ → x.eval cx = .ok v → v.fits τ = true
  | .val w, τ, v, hty, h => by
    simp only [Expr.ty?] at hty
    split at hty
    · rename_i hfit
      simp only [Option.some.injEq] at hty
      simp only [Expr.eval, Except.ok.injEq] at h
      subst hty; subst h; exact hfit
    · cases hty
  | .ref r, τ, v, hty, h => Ref.eval_fits hcx r hty h
  | .un (.neg σ) a, τ, v, hty, h => by
    simp only [Expr.ty?] at hty
    split at hty
    · split at hty
      · cases hty
        simp only [Expr.eval] at h
        split at h
        · exact UOp.apply_neg_fits h
        · cases h
      · cases hty
    · cases hty
  | .un .not a, τ, v, hty, h => by
    simp only [Expr.ty?] at hty
    split at hty
    · cases hty
      simp only [Expr.eval] at h
      split at h
      · exact UOp.apply_not_fits h
      · cases h
    · cases hty
  | .bin op a b, τ, v, hty, h => by
    simp only [Expr.ty?] at hty
    split at hty
    · cases op <;> simp only [BOp.ty?] at hty <;> simp only [Expr.eval] at h
      · split at hty
        · cases hty
          split at h
          · exact BOp.apply_arith_fits h
          all_goals cases h
        · cases hty
      iterate 4
        (split at hty
         · cases hty
           split at h
           · exact BOp.apply_bool_fits (by intro o σ hc; cases hc) (by intro hc; cases hc) h
           all_goals cases h
         · cases hty)
      case concat =>
        split at hty
        · cases hty
          split at h
          · exact BOp.apply_concat_fits h
          all_goals cases h
        · cases hty
      all_goals
        split at hty
        · cases hty
          repeat' split at h
          all_goals first
            | (cases h; rfl)
            | cases h
        · cases hty
    · cases hty


/-! ### Times: below `2^53`, and no pending entry before the current time -/

/-- The times of a configuration are in order and bounded: the current time is below `2^53` and
no later than any pending entry's, and every pending entry's time is below `2^53`. -/
def Cfg.TimeOK (c : Cfg) : Prop :=
  c.time < timeLimit ∧ ∀ x ∈ c.pending, c.time ≤ x.time ∧ x.time < timeLimit

theorem mem_insertByTime {q : List Entry} {y x : Entry} : x ∈ insertByTime q y ↔ x = y ∨ x ∈ q := by
  rw [(insertByTime_perm q y).mem_iff]; simp

theorem mem_foldl_insertByTime {x : Entry} : (l q : List Entry) →
    x ∈ l.foldl insertByTime q → x ∈ q ∨ x ∈ l
  | [], q, h => Or.inl h
  | y :: ys, q, h => by
    rcases mem_foldl_insertByTime ys _ h with h | h
    · rcases mem_insertByTime.mp h with rfl | h
      · exact Or.inr List.mem_cons_self
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem later_ok {e cp : Entry} {i b : Nat} (h : later e i b = .ok cp) :
    e.time ≤ cp.time ∧ cp.time < timeLimit := by
  unfold later at h
  split at h
  · cases h
  · rename_i hl; cases h; exact ⟨Nat.le_add_right _ _, Nat.lt_of_not_le hl⟩


/-- What filling keeps: times in order and below `2^53`. -/
theorem crashOne_timeOK {c c' : Cfg} {fi m : Nat} {r : Option Nat} {b : Bool}
    (h : c.crashOne fi m r = .ok (c', b)) (ht : c.TimeOK) : c'.TimeOK := by
  unfold Cfg.crashOne at h
  split at h
  · split at h
    · split at h
      · cases h; exact ⟨ht.1, fun x hx => ht.2 x (List.mem_filter.mp hx).1⟩
      · split at h
        · cases h
        · rename_i hlt
          cases h
          refine ⟨ht.1, fun x hx => ?_⟩
          simp only [Cfg.enq] at hx ⊢
          rcases mem_insertByTime.mp hx with rfl | hx
          · exact ⟨Nat.le_add_right _ _, Nat.lt_of_not_le hlt⟩
          · exact ht.2 x (List.mem_filter.mp hx).1
    · cases h; exact ht
  · cases h; exact ht

theorem crashAll_timeOK {fi : Nat} {r : Option Nat} : (ms : List Nat) → {c c' : Cfg} → {any b : Bool} →
    c.crashAll fi r ms any = .ok (c', b) → c.TimeOK → c'.TimeOK
  | [], c, c', any, b, h, ht => by
    simp only [Cfg.crashAll, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ht
  | m :: ms, c, c', any, b, h, ht => by
    simp only [Cfg.crashAll] at h
    split at h
    · cases h
    · rename_i c1 b1 h1
      exact crashAll_timeOK ms h (crashOne_timeOK h1 ht)

theorem instOp_timeOK {c c' : Cfg} {o : IOp} (h : c.instOp o = .ok c') (ht : c.TimeOK) : c'.TimeOK := by
  unfold Cfg.instOp at h
  split at h
  · split at h
    · cases h
    · rename_i c1 any h1
      have h1t := crashAll_timeOK _ h1 ht
      have hti := (crashAll_core _ h1).1
      split at h
      · split at h
        · cases h
          refine ⟨h1t.1, fun x hx => ?_⟩
          simp only [Cfg.enq] at hx ⊢
          rcases mem_insertByTime.mp hx with rfl | hx
          · rw [hti]; exact ⟨Nat.le_refl _, ht.1⟩
          · exact h1t.2 x hx
        · cases h; exact h1t
      · cases h; exact h1t
  · split at h
    · split at h
      · cases h; exact ht
      · cases h; exact ht
    · cases h; exact ht

theorem fill_timeOK : {c c' : Cfg} → {acts : List Act} → {ds : List Nat} → fill c acts ds = .ok c' →
    c.TimeOK → (∀ a ∈ acts, ActOKW c.time a) → c'.TimeOK
  | c, c', [], ds, h, ht, _ => by simp only [fill, Except.ok.injEq] at h; subst h; exact ht
  | c, c', .inst o :: as, ds, h, ht, ha => by
    simp only [fill] at h
    split at h
    · cases h
    · rename_i c1 h1
      have htt := (instOp_core h1).1
      exact fill_timeOK h (instOp_timeOK h1 ht) (fun a h' => by rw [htt]; exact ha a (List.mem_cons_of_mem _ h'))
  | c, c', .ins _ _ _ e :: as, ds, h, ht, ha => by
    simp only [fill] at h
    have hae : ActOK c.time (.ins _ _ _ e) := (ha _ List.mem_cons_self).resolve_right (by simp [Act.isInst])
    refine fill_timeOK h ⟨ht.1, fun x hx => ?_⟩ (fun a h' => ha a (List.mem_cons_of_mem _ h'))
    simp only [Cfg.enq] at hx ⊢
    rcases mem_insertByTime.mp hx with rfl | hx
    · exact ⟨hae.1, hae.2 ht.1⟩
    · exact ht.2 x hx
  | c, c', .hole ri r dm waited num den :: as, ds, h, ht, ha => by
    simp only [fill] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i _ hlt
        refine fill_timeOK h ⟨ht.1, fun x hx => ?_⟩ (fun a h' => ha a (List.mem_cons_of_mem _ h'))
        simp only [Cfg.enq] at hx ⊢
        rcases mem_insertByTime.mp hx with rfl | hx
        · exact ⟨Nat.le_add_right _ _, Nat.lt_of_not_le hlt⟩
        · exact ht.2 x hx
  | c, c', .rm ri rid :: as, ds, h, ht, ha => by
    simp only [fill] at h
    exact fill_timeOK h ⟨ht.1, fun x hx => ht.2 x (List.mem_filter.mp hx).1⟩
      (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .note _ :: as, ds, h, ht, ha => by
    simp only [fill] at h
    exact fill_timeOK h ht (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .fail _ :: as, ds, h, ht, ha => by simp only [fill] at h; cases h
  | c, c', .put e :: as, ds, h, ht, ha => by
    simp only [fill] at h
    have hae : ActOK c.time (.put e) := (ha _ List.mem_cons_self).resolve_right (by simp [Act.isInst])
    refine fill_timeOK h ⟨ht.1, fun x hx => ?_⟩ (fun a h' => ha a (List.mem_cons_of_mem _ h'))
    simp only [Cfg.enq] at hx ⊢
    rcases mem_insertByTime.mp hx with rfl | hx
    · exact ⟨hae.1, hae.2 ht.1⟩
    · exact ht.2 x hx
  | c, c', .prop l k ord _ m :: as, ds, h, ht, ha => by
    simp only [fill] at h
    split at h
    · cases h
    · rename_i hlt
      have hge : c.time ≤ c.propTime l k ord (ds.headD 0) := by
        unfold Cfg.propTime; split
        · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)
        · exact Nat.le_add_right _ _
      refine fill_timeOK h ⟨ht.1, fun x hx => ?_⟩ (fun a h' => ha a (List.mem_cons_of_mem _ h'))
      simp only [Cfg.propagate, Cfg.enq] at hx ⊢
      rcases mem_insertByTime.mp hx with rfl | hx
      · exact ⟨hge, Nat.lt_of_not_le hlt⟩
      · exact ht.2 x hx

theorem mem_putAll {c : Cfg} {outs : List Entry} {x : Entry} (h : x ∈ (c.putAll outs).pending) :
    x ∈ c.pending ∨ x ∈ outs := by
  simp only [Cfg.putAll] at h
  have : ∀ (l : List Entry) (q : List Entry), x ∈ l.foldl insertByTime q → x ∈ q ∨ x ∈ l := by
    intro l
    induction l with
    | nil => intro q h; exact Or.inl h
    | cons y ys ih =>
      intro q h
      rcases ih _ h with h | h
      · rcases mem_insertByTime.mp h with rfl | h
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
  rcases this _ _ h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_filter.mp h).1

theorem pauseCopies_times {act : List (Nat × Fault)} {ms : List MState} {n : Nat} {e x : Entry}
    (hx : x ∈ pauseCopies act ms n e) (he : e.time < timeLimit) : e.time ≤ x.time ∧ x.time < timeLimit := by
  simp only [pauseCopies, List.mem_filterMap] at hx
  obtain ⟨p, -, hp⟩ := hx
  split at hp
  · split at hp
    · split at hp
      · split at hp
        · simp only [Option.some.injEq] at hp
          subst hp
          simp only []
          split
          · rename_i h; exact ⟨h.1, h.2⟩
          · exact ⟨Nat.le_refl _, he⟩
        · cases hp
      · cases hp
    · cases hp
  · cases hp

/-- A successful delivery keeps the times in order and bounded. -/
theorem deliver_timeOK {sys : Sys} {mask : List Bool} {c c' : Cfg} {k : Nat} {wds : List Nat} (ht : c.TimeOK)
    (h : deliverAt sys mask c k wds = some (.ok c')) : c'.TimeOK := by
  obtain ⟨e0, c1, e, wr, he, hmin, hfr, he1, hf⟩ := deliver_ok_form h
  have hek : e0 ∈ c.pending := List.mem_of_getElem? he
  have het : e.time = e0.time := by rw [he1]
  have hel0 : e0.time < timeLimit := (ht.2 e0 hek).2
  have hel : e.time < timeLimit := het ▸ hel0
  -- every entry left of the old queue is at `e.time` or later
  have hold : ∀ x ∈ (c1.pop k e).pending, e.time ≤ x.time ∧ x.time < timeLimit := by
    intro x hx
    have hx' : x ∈ c.pending := by
      have : x ∈ c1.pending := List.mem_of_mem_eraseIdx hx
      rwa [hfr.pending] at this
    exact ⟨het ▸ hmin x hx', (ht.2 x hx').2⟩
  have henq : ∀ (d : Cfg) (cp : Entry), d.time = e.time →
      (∀ x ∈ d.pending, e.time ≤ x.time ∧ x.time < timeLimit) →
      e.time ≤ cp.time ∧ cp.time < timeLimit → (d.enq cp).TimeOK := by
    intro d cp hd hp hcp
    refine ⟨by simp only [Cfg.enq]; rw [hd]; exact hel, fun x hx => ?_⟩
    simp only [Cfg.enq] at hx ⊢
    rw [hd]
    rcases mem_insertByTime.mp hx with rfl | hx
    · exact hcp
    · exact hp x hx
  have hcommit : ∀ ws ms bs, phase2 sys (c1.popP (sys.active mask) sys.sig.machines k e) e ws c1.machines = .ok (ms, bs) →
      ∀ x ∈ ((c1.popP (sys.active mask) sys.sig.machines k e).commit sys.sig.machines ms bs).pending,
        e.time ≤ x.time ∧ x.time < timeLimit := by
    intro ws ms bs _ x hx
    simp only [Cfg.commit] at hx
    rcases mem_putAll (List.mem_filter.mp hx).1 with hx | hx
    · exact hold x hx
    · exact pauseCopies_times hx hel
  rcases hf with (rfl | ⟨i, b, cp, hcp, rfl⟩ | ⟨ws, ms, bs, c2, hp, hfill, rfl | ⟨i, b, cp, hcp, rfl⟩⟩) | hw
  · exact ⟨hel, hold⟩
  · exact henq _ cp rfl hold (later_ok hcp)
  · exact fill_timeOK hfill ⟨hel, hcommit ws ms bs hp⟩ (fun a ha => Or.inl (settleOut_ok _ _ _ _ _ (phase2_out_times hp _) a ha))
  · have h2 := fill_timeOK hfill ⟨hel, hcommit ws ms bs hp⟩ (fun a ha => Or.inl (settleOut_ok _ _ _ _ _ (phase2_out_times hp _) a ha))
    have hf2 := fill_frameW hfill
    exact henq _ cp hf2.2.1 (fun x hx => ⟨by have := (h2.2 x hx).1; rw [hf2.2.1] at this; exact this, (h2.2 x hx).2⟩)
      (later_ok hcp)
  · have hpw : (c.popW e0).TimeOK := ⟨hel0, fun x hx => by
      have hx' : x ∈ c.pending := List.mem_of_mem_erase hx
      exact ⟨hmin x hx', (ht.2 x hx').2⟩⟩
    exact fill_timeOK hw hpw (worldStep_ok _ _ _)

/-! ### The queue stays sorted by time -/

/-- The pending entries are sorted by time. -/
def Cfg.Sorted (c : Cfg) : Prop := c.pending.Pairwise (fun a b => a.time ≤ b.time)

theorem insertByTime_sorted {q : List Entry} (hq : q.Pairwise (fun a b => a.time ≤ b.time))
    (y : Entry) : (insertByTime q y).Pairwise (fun a b => a.time ≤ b.time) := by
  induction q with
  | nil => exact List.pairwise_singleton _ _
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hq
    simp only [insertByTime]
    split
    · rename_i hlt
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hq⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_of_lt hlt
      · exact Nat.le_trans (Nat.le_of_lt hlt) (hx z hz)
    · rename_i hlt
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hxs⟩
      rcases mem_insertByTime.mp hz with rfl | hz
      · exact Nat.le_of_not_lt hlt
      · exact hx z hz

theorem foldl_insertByTime_sorted : (l : List Entry) → {q : List Entry} →
    q.Pairwise (fun a b => a.time ≤ b.time) →
    (l.foldl insertByTime q).Pairwise (fun a b => a.time ≤ b.time)
  | [], _, hq => hq
  | y :: ys, _, hq => foldl_insertByTime_sorted ys (insertByTime_sorted hq y)

/-- What filling keeps: the queue sorted by time. -/
theorem crashOne_sorted {c c' : Cfg} {fi m : Nat} {r : Option Nat} {b : Bool}
    (h : c.crashOne fi m r = .ok (c', b)) (hs : c.pending.Pairwise (fun a b => a.time ≤ b.time)) :
    c'.pending.Pairwise (fun a b => a.time ≤ b.time) := by
  unfold Cfg.crashOne at h
  split at h
  · split at h
    · split at h
      · cases h; exact hs.sublist List.filter_sublist
      · split at h
        · cases h
        · cases h; exact insertByTime_sorted (hs.sublist List.filter_sublist) _
    · cases h; exact hs
  · cases h; exact hs

theorem crashAll_sorted {fi : Nat} {r : Option Nat} : (ms : List Nat) → {c c' : Cfg} → {any b : Bool} →
    c.crashAll fi r ms any = .ok (c', b) → c.pending.Pairwise (fun a b => a.time ≤ b.time) →
    c'.pending.Pairwise (fun a b => a.time ≤ b.time)
  | [], c, c', any, b, h, hs => by
    simp only [Cfg.crashAll, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hs
  | m :: ms, c, c', any, b, h, hs => by
    simp only [Cfg.crashAll] at h
    split at h
    · cases h
    · rename_i c1 b1 h1
      exact crashAll_sorted ms h (crashOne_sorted h1 hs)

theorem instOp_sorted {c c' : Cfg} {o : IOp} (h : c.instOp o = .ok c')
    (hs : c.pending.Pairwise (fun a b => a.time ≤ b.time)) : c'.pending.Pairwise (fun a b => a.time ≤ b.time) := by
  unfold Cfg.instOp at h
  split at h
  · split at h
    · cases h
    · rename_i c1 any h1
      have h1s := crashAll_sorted _ h1 hs
      split at h
      · split at h
        · cases h; exact insertByTime_sorted h1s _
        · cases h; exact h1s
      · cases h; exact h1s
  · split at h
    · split at h
      · cases h; exact hs
      · cases h; exact hs
    · cases h; exact hs

theorem fill_sorted : {c c' : Cfg} → {acts : List Act} → {ds : List Nat} →
    fill c acts ds = .ok c' → c.pending.Pairwise (fun a b => a.time ≤ b.time) →
    c'.pending.Pairwise (fun a b => a.time ≤ b.time)
  | c, c', [], ds, h, hs => by simp only [fill, Except.ok.injEq] at h; subst h; exact hs
  | c, c', .inst o :: as, ds, h, hs => by
    simp only [fill] at h
    split at h
    · cases h
    · rename_i c1 h1
      exact fill_sorted h (instOp_sorted h1 hs)
  | c, c', .ins _ _ _ e :: as, ds, h, hs => by
    simp only [fill] at h
    exact fill_sorted h (insertByTime_sorted hs e)
  | c, c', .hole ri r dm waited num den :: as, ds, h, hs => by
    simp only [fill] at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact fill_sorted h (insertByTime_sorted hs _)
  | c, c', .rm ri rid :: as, ds, h, hs => by
    simp only [fill] at h
    exact fill_sorted h (hs.sublist List.filter_sublist)
  | c, c', .note _ :: as, ds, h, hs => by
    simp only [fill] at h
    exact fill_sorted h hs
  | c, c', .fail _ :: as, ds, h, hs => by simp only [fill] at h; cases h
  | c, c', .put e :: as, ds, h, hs => by
    simp only [fill] at h
    exact fill_sorted h (insertByTime_sorted hs e)
  | c, c', .prop l k ord _ m :: as, ds, h, hs => by
    simp only [fill] at h
    split at h
    · cases h
    · exact fill_sorted h (insertByTime_sorted hs _)

theorem putAll_sorted {c : Cfg} (hs : c.pending.Pairwise (fun a b => a.time ≤ b.time)) (outs : List Entry) :
    (c.putAll outs).pending.Pairwise (fun a b => a.time ≤ b.time) := by
  simp only [Cfg.putAll]
  generalize outs.filter Entry.isEvent = l
  induction l generalizing c with
  | nil => exact hs
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (c := c.enq x) (insertByTime_sorted hs x)

/-- A successful delivery keeps the queue sorted. -/
theorem deliver_sorted {sys : Sys} {mask : List Bool} {c c' : Cfg} {k : Nat} {wds : List Nat} (hs : c.Sorted)
    (h : deliverAt sys mask c k wds = some (.ok c')) : c'.Sorted := by
  obtain ⟨e0, c1, e, wr, _, _, hfr, _, hf⟩ := deliver_ok_form h
  have hp : (c1.pop k e).pending.Pairwise (fun a b => a.time ≤ b.time) := by
    simp only [Cfg.pop, hfr.pending]; exact hs.sublist (List.eraseIdx_sublist _ _)
  have hc : ∀ ms bs, ((c1.popP (sys.active mask) sys.sig.machines k e).commit sys.sig.machines ms bs).pending.Pairwise
      (fun a b => a.time ≤ b.time) := fun ms bs => (putAll_sorted hp _).sublist List.filter_sublist
  rcases hf with (rfl | ⟨i, b, cp, _, rfl⟩ | ⟨ws, ms, bs, c2, _, hfill, rfl | ⟨i, b, cp, _, rfl⟩⟩) | hw
  · exact hp
  · exact insertByTime_sorted hp cp
  · exact fill_sorted hfill (hc ms bs)
  · exact insertByTime_sorted (fill_sorted hfill (hc ms bs)) cp
  · exact fill_sorted hw (hs.sublist (List.erase_sublist ..))

theorem initCfg_pending (sys : Sys) (mask : List Bool) :
    (sys.initCfg mask).pending =
      (sys.active mask).foldl sys.edgeStep ((sys.active mask).foldl injectStep sys.init.pending) := rfl

theorem foldl_edgeStep_sorted (sys : Sys) : (l : List (Nat × Fault)) → {q : List Entry} →
    q.Pairwise (fun a b => a.time ≤ b.time) →
    (l.foldl sys.edgeStep q).Pairwise (fun a b => a.time ≤ b.time)
  | [], _, hq => hq
  | p :: ps, _, hq => foldl_edgeStep_sorted sys ps (by
      unfold Sys.edgeStep; split
      · split
        · exact insertByTime_sorted (insertByTime_sorted hq _) _
        · exact insertByTime_sorted hq _
        · exact hq
      · split
        · exact insertByTime_sorted hq _
        · exact hq)

theorem mem_foldl_edgeStep {sys : Sys} {x : Entry} : (l : List (Nat × Fault)) → (q : List Entry) →
    x ∈ l.foldl sys.edgeStep q → x ∈ q ∨ (∃ p ∈ l, p.2.kind.isRes = true ∧ ∃ a u, p.2.window = some (a, u) ∧
      (x.time = a ∨ u = some x.time)) ∨ ∃ p ∈ l, x.time = p.2.at_
  | [], q, h => Or.inl h
  | p :: ps, q, h => by
    rcases mem_foldl_edgeStep ps _ h with h | ⟨p', hp', hr, a, u, hw, ht⟩ | ⟨p', hp', ht⟩
    · unfold Sys.edgeStep at h
      split at h
      · rename_i hc
        have hr : p.2.kind.isRes = true := by simp only [Sys.edgeOk, Bool.and_eq_true] at hc; exact hc.1
        split at h
        · rename_i a u hw
          rcases mem_insertByTime.mp h with rfl | h
          · exact Or.inr (Or.inl ⟨p, List.mem_cons_self, hr, a, some u, hw, Or.inr rfl⟩)
          · rcases mem_insertByTime.mp h with rfl | h
            · exact Or.inr (Or.inl ⟨p, List.mem_cons_self, hr, a, some u, hw, Or.inl rfl⟩)
            · exact Or.inl h
        · rename_i a hw
          rcases mem_insertByTime.mp h with rfl | h
          · exact Or.inr (Or.inl ⟨p, List.mem_cons_self, hr, a, none, hw, Or.inl rfl⟩)
          · exact Or.inl h
        · exact Or.inl h
      · split at h
        · rcases mem_insertByTime.mp h with rfl | h
          · exact Or.inr (Or.inr ⟨p, List.mem_cons_self, rfl⟩)
          · exact Or.inl h
        · exact Or.inl h
    · exact Or.inr (Or.inl ⟨p', List.mem_cons_of_mem _ hp', hr, a, u, hw, ht⟩)
    · exact Or.inr (Or.inr ⟨p', List.mem_cons_of_mem _ hp', ht⟩)

theorem foldl_injectStep_sorted : (l : List (Nat × Fault)) → {q : List Entry} →
    q.Pairwise (fun a b => a.time ≤ b.time) →
    (l.foldl injectStep q).Pairwise (fun a b => a.time ≤ b.time)
  | [], _, hq => hq
  | p :: ps, _, hq => foldl_injectStep_sorted ps (by
      unfold injectStep; split
      · exact insertByTime_sorted hq _
      · exact hq)

theorem mem_foldl_injectStep {x : Entry} : (l : List (Nat × Fault)) → (q : List Entry) →
    x ∈ l.foldl injectStep q → x ∈ q ∨ ∃ p ∈ l, x.time = p.2.at_
  | [], q, h => Or.inl h
  | p :: ps, q, h => by
    rcases mem_foldl_injectStep ps _ h with h | ⟨p', hp', ht⟩
    · unfold injectStep at h
      split at h
      · rcases mem_insertByTime.mp h with rfl | h
        · exact Or.inr ⟨p, List.mem_cons_self, rfl⟩
        · exact Or.inl h
      · exact Or.inl h
    · exact Or.inr ⟨p', List.mem_cons_of_mem _ hp', ht⟩

/-- Inserting the injected entries keeps a sorted queue sorted. -/
theorem initCfg_sorted (sys : Sys) (mask : List Bool) (h : sys.init.Sorted) :
    (sys.initCfg mask).Sorted := by
  simp only [Cfg.Sorted, initCfg_pending]
  exact foldl_edgeStep_sorted sys _ (foldl_injectStep_sorted _ h)

/-- **The queue is sorted in every reachable state** when it is sorted initially. -/
theorem sorted_invariant_of_init (sys : Sys) (h : sys.init.Sorted) :
    (Sys.lts sys).Invariant (fun s => s.cfg.Sorted) := by
  refine LTS.safe_of_inductive (I := fun s => s.cfg.Sorted) ⟨?_, ?_⟩ (fun _ h => h)
  · intro s hs
    obtain ⟨mask, _, rfl⟩ := hs
    exact initCfg_sorted sys mask h
  · intro s l t hs hst
    cases s with
    | err m c => exact absurd hst id
    | run m c =>
      obtain ⟨k, hst'⟩ := step_deliverAt (show Step sys m c l t from hst)
      cases hd : deliverAt (sys.resolve l.draws) m c k l.wdraws with
      | none => rw [hd] at hst'; cases hst'
      | some r =>
        rw [hd] at hst'
        cases r with
        | error err => cases hst'; exact hs
        | ok c' => cases hst'; exact deliver_sorted hs hd

/-- The edges of a resource fault's window are below `2^53`. -/
def Fault.edgesBelow (f : Fault) : Bool :=
  !f.kind.isRes || match f.window with
    | none => true
    | some (a, u) => decide (a < timeLimit) && u.all (fun u => decide (u < timeLimit))

/-- The initial time is 0, and every initial pending entry, injected entry and fault edge is below
`2^53`. -/
def Sys.TimesOK (sys : Sys) : Prop :=
  sys.init.time = 0 ∧ (∀ x ∈ sys.init.pending, x.time < timeLimit) ∧
    ∀ f ∈ sys.faults, f.at_ < timeLimit ∧ f.edgesBelow = true

theorem initCfg_timeOK (sys : Sys) (mask : List Bool) (h : sys.TimesOK) : (sys.initCfg mask).TimeOK := by
  obtain ⟨h0, hp, hf⟩ := h
  refine ⟨by simp only [Sys.initCfg]; rw [h0]; decide, fun x hx => ?_⟩
  rw [initCfg_pending] at hx
  simp only [Sys.initCfg]
  rw [h0]
  refine ⟨Nat.zero_le _, ?_⟩
  rcases mem_foldl_edgeStep _ _ hx with hx | ⟨p, hpm, hr, a, u, hw, ht⟩ | ⟨p, hpm, ht⟩
  · rcases mem_foldl_injectStep _ _ hx with hx | ⟨p, hpm, ht⟩
    · exact hp x hx
    · rw [ht]
      have hmem : p.2 ∈ sys.faults := (List.of_mem_zip (List.mem_filter.mp hpm).1).2
      exact (hf _ hmem).1
  · have hmem : p.2 ∈ sys.faults := (List.of_mem_zip (List.mem_filter.mp hpm).1).2
    have he := (hf _ hmem).2
    simp only [Fault.edgesBelow, hr, hw, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq, Option.all_eq_true] at he
    rcases ht with ht | ht
    · rw [ht]; exact he.1
    · subst ht; exact he.2 _ rfl
  · rw [ht]
    have hmem : p.2 ∈ sys.faults := (List.of_mem_zip (List.mem_filter.mp hpm).1).2
    exact (hf _ hmem).1

/-- **Times stay in order and below `2^53`** in every reachable state. -/
theorem time_invariant (sys : Sys) (h : sys.TimesOK) :
    (Sys.lts sys).Invariant (fun s => s.cfg.TimeOK) := by
  refine LTS.safe_of_inductive (I := fun s => s.cfg.TimeOK) ⟨?_, ?_⟩ (fun _ h => h)
  · intro s hs
    obtain ⟨mask, _, rfl⟩ := hs
    exact initCfg_timeOK sys mask h
  · intro s l t hs hst
    cases s with
    | err m c => exact absurd hst id
    | run m c =>
      obtain ⟨k, hst'⟩ := step_deliverAt (show Step sys m c l t from hst)
      cases hd : deliverAt (sys.resolve l.draws) m c k l.wdraws with
      | none => rw [hd] at hst'; cases hst'
      | some r =>
        rw [hd] at hst'
        cases r with
        | error err => cases hst'; exact hs
        | ok c' => cases hst'; exact deliver_timeOK hs hd

/-! ### Well-formedness: no step of a well-formed system fails with `sort` -/

/-- A well-typed delay: a computed one has a sort. -/
def Delay.wt {S : Sig} {me : Fin S.machines} : Delay S me → Bool
  | .fixed _ => true
  | .expr x _ => x.ty?.isSome

/-- A well-typed effect: the right-hand side of a `set` has the sort of the variable (ranges
aside: a value out of the variable's range is `overflow`, not `sort`); every payload expression
has a sort. -/
def Effect.wt {S : Sig} {me : Fin S.machines} : Effect S me → Bool
  | .set v rhs => match rhs.ty? with
    | some υ => υ.comparable ((S.vars me).get v)
    | none => false
  | .emit _ _ pl => pl.all (fun p => p.2.ty?.isSome)
  | .timer _ d _ pl => d.wt && pl.all (fun p => p.2.ty?.isSome)
  | .cancel _ => true
  | .reply _ _ pl => pl.all (fun p => p.2.ty?.isSome)
  | .request _ _ _ _ _ _ _ _ pl => pl.all (fun p => p.2.ty?.isSome)
  | .release _ _ _ => true
  | .send _ _ _ _ sz _ pl => sz.all (fun x => x.ty?.isSome) && pl.all (fun p => p.2.ty?.isSome)

/-- A well-typed transition: a Boolean guard and well-typed effects. -/
def Trans.wt {S : Sig} {me : Fin S.machines} (t : Trans S me) : Bool :=
  t.guard.ty? == some .bool && t.effects.all Effect.wt

def Sig.shapedb (S : Sig) (ms : List MState) : Bool :=
  decide (ms.length = S.machines) &&
    (finList S.machines).all (fun m => match ms[m.val]? with
      | some x => decide (x.ctrl < (S.states m).length) && varsFitb (S.vars m) x.vars
      | none => false)

/-- The well-formedness check of a system, decidable: the initial configuration has the shape of
the signature, starts at time 0 with a time-sorted queue of entries below `2^53`, injected entries
are below `2^53`, and every transition is well-typed. -/
def Sys.wfCore (sys : Sys) : Bool :=
  sys.sig.shapedb sys.init.machines && sys.init.time == 0 &&
  sys.init.pending.all (fun x => decide (x.time < timeLimit)) &&
  sys.faults.all (fun f => decide (f.at_ < timeLimit) && f.edgesBelow) &&
  decide (sys.init.pending.Pairwise (fun a b => a.time ≤ b.time)) &&
  (finList sys.sig.machines).all (fun m => (sys.trans m).all Trans.wt)

/-- The well-formedness check: the core check and every sampled distribution has a value to draw
(an empty choice, `uniform` with `hi < lo` and an empty table are refused). -/
def Sys.wf (sys : Sys) : Bool := sys.wfCore && sys.dists.all Dist.wf

/-- A well-formed system (`Sys.wf` holds). -/
def Sys.WF (sys : Sys) : Prop := sys.wf = true

theorem WF.core {sys : Sys} (h : sys.WF) : sys.wfCore = true := by
  simp only [Sys.WF, Sys.wf, Bool.and_eq_true] at h; exact h.1

theorem WF.dists {sys : Sys} (h : sys.WF) : ∀ d ∈ sys.dists, d.wf = true := by
  simp only [Sys.WF, Sys.wf, Bool.and_eq_true, List.all_eq_true] at h; exact h.2

instance (sys : Sys) : Decidable sys.WF := inferInstanceAs (Decidable (sys.wf = true))

theorem mem_finList : (n : Nat) → (m : Fin n) → m ∈ finList n
  | n + 1, m => by
    simp only [finList, List.mem_cons, List.mem_map]
    cases m using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j, mem_finList n j, rfl⟩

theorem shapedb_sound {S : Sig} {ms : List MState} (h : S.shapedb ms = true) : S.Shaped ms := by
  simp only [Sig.shapedb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun m x hx => ?_⟩
  have := h.2 m (mem_finList _ m)
  rw [hx] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, varsFitb_sound _ _ this.2⟩

theorem WF.shaped {sys : Sys} (h : sys.WF) : sys.init.Shaped sys := by
  replace h := WF.core h
  simp only [Sys.wfCore, Bool.and_eq_true] at h
  exact shapedb_sound h.1.1.1.1.1

theorem WF.timesOK {sys : Sys} (h : sys.WF) : sys.TimesOK := by
  replace h := WF.core h
  simp only [Sys.wfCore, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

theorem WF.sorted {sys : Sys} (h : sys.WF) : sys.init.Sorted := by
  replace h := WF.core h
  simp only [Sys.wfCore, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem Effect.wt_withAfter {S : Sig} {me : Fin S.machines} (a : Nat) (e : Effect S me) :
    (e.withAfter a).wt = e.wt := by
  cases e with
  | set v rhs =>
    cases rhs with
    | val w =>
      cases w with
      | int n =>
        simp only [Effect.withAfter, Effect.wt, Expr.ty?, Val.ty, Val.fits]
        simp only [Int.le_refl, decide_true, Bool.and_self, ite_true]
        cases (S.vars me).get v <;> rfl
      | _ => rfl
    | _ => rfl
  | send ev l f r sz chk pl =>
    cases sz with
    | none => rfl
    | some x =>
      cases x with
      | val w =>
        cases w with
        | int n => cases chk <;> simp [Effect.withAfter, Effect.wt, Expr.ty?, Val.fits, Val.ty]
        | _ => rfl
      | _ => rfl
  | timer n d ev pl => cases d <;> rfl
  | _ => rfl

theorem mapIdx_all {α β : Type} (f : Nat → α → β) (p : β → Bool) (q : α → Bool)
    (h : ∀ i x, p (f i x) = q x) (l : List α) : (l.mapIdx f).all p = l.all q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_mapIdx]
  constructor
  · intro H x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have := H _ ⟨i, hi, rfl⟩
    rwa [h] at this
  · rintro H b ⟨i, hi, rfl⟩
    rw [h]
    exact H _ (List.getElem_mem hi)

/-- Substituting draws keeps a system well-formed: it changes only the delays of effects. -/
theorem resolve_wf {sys : Sys} (h : sys.WF) (ds : List Nat) : (sys.resolve ds).WF := by
  have key : (sys.resolve ds).wfCore = sys.wfCore := by
    unfold Sys.wfCore
    simp only [resolve_sig, resolve_init]
    congr 1
    congr 1
    funext m
    simp only [Sys.resolve]
    apply mapIdx_all
    intro i t
    simp only [Trans.wt]
    congr 1
    apply mapIdx_all
    intro j eff
    cases sys.siteDraw ds m.val i j with
    | none => rfl
    | some a => exact Effect.wt_withAfter a eff
  have hd : (sys.resolve ds).dists = sys.dists := rfl
  have h1 := WF.core h
  have h2 := WF.dists h
  unfold Sys.WF Sys.wf
  rw [key, h1, hd]
  simpa [List.all_eq_true] using h2

/-- **The executable delivery is proved against the relation** (`deliver_eq_step`, for a
well-formed system). -/
theorem deliver_iff_step {sys : Sys} (_hwf : sys.WF) {mask : List Bool} {c : Cfg} {l : Label}
    {t : State} :
    (deliver sys mask c l).map (outcome mask c) = some t ↔ Step sys mask c l t :=
  deliver_eq_step

/-- **The queue is sorted in every reachable state** of a well-formed system. -/
theorem sorted_invariant (sys : Sys) (h : sys.WF) :
    (Sys.lts sys).Invariant (fun s => s.cfg.Sorted) :=
  sorted_invariant_of_init sys (WF.sorted h)

theorem WF.trans {sys : Sys} (h : sys.WF) (m : Fin sys.sig.machines) :
    ∀ t ∈ sys.trans m, t.wt = true := by
  replace h := WF.core h
  simp only [Sys.wfCore, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 m (mem_finList _ m)

/-! #### Well-typed expressions do not fail with `sort` -/

theorem Val.num_of_fits {v : Val} {τ : Ty} (h : v.fits τ = true) (hi : τ.isInt = true) :
    ∃ q, v.num? = some q := by
  cases v <;> cases τ <;> simp_all [Val.fits, Ty.isInt, Val.num?]

theorem Val.bool_of_fits {v : Val} (h : v.fits .bool = true) : ∃ b, v = .bool b := by
  cases v <;> simp_all [Val.fits]

theorem Val.sameSort_of_fits {v w : Val} {τ υ : Ty} (hv : v.fits τ = true) (hw : w.fits υ = true)
    (hc : τ.comparable υ = true) : Val.sameSort v w.ty = true := by
  cases v <;> cases w <;> cases τ <;> cases υ <;> simp_all [Val.fits, Ty.comparable, Val.sameSort, Val.ty]

theorem checked_ne_sort (τ : ATy) (a b r : Int) : checked τ a b r ≠ .error .sort := by
  unfold checked
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · split <;> intro h <;> cases h

theorem AOp.apply_ne_sort (op : AOp) (τ : ATy) (a b : Int) : op.apply τ a b ≠ .error .sort := by
  cases op <;> simp only [AOp.apply]
  all_goals
    repeat' split
    all_goals first
      | exact checked_ne_sort _ _ _ _
      | exact ratChecked_ne (by decide) (by decide)
      | (intro h; cases h)

/-- Arithmetic on two numbers does not fail with `sort`. -/
theorem BOp.apply_arith_ne_sort {op : AOp} {τ : ATy} {x y : Val} {a b : Rat} (hx : x.num? = some a)
    (hy : y.num? = some b) : BOp.apply (.arith op τ) x y ≠ .error .sort := by
  simp only [BOp.apply]
  unfold arithVals
  split
  · exact AOp.apply_ne_sort _ _ _ _
  · rw [hx, hy]
    cases τ
    · exact ratApply_ne (by decide) (by decide) (by decide)
    · intro h; cases h

/-- A string joined with a string or a number of a numeric sort is never a sort error. -/
theorem BOp.apply_concat_ne_sort {x y : Val} {a b : Ty}
    (hc : ((a == .str && (b == .str || b.isInt)) || (a.isInt && b == .str)) = true)
    (hx : x.fits a = true) (hy : y.fits b = true) : BOp.apply .concat x y ≠ .error .sort := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨rfl, hb⟩ | ⟨ha, rfl⟩
  · obtain ⟨s, rfl⟩ := Val.str_of_fits hx
    rcases hb with rfl | hb
    · obtain ⟨t, rfl⟩ := Val.str_of_fits hy
      simp [BOp.apply]
    · obtain ⟨q, hq⟩ := Val.num_of_fits hy hb
      cases y <;> simp_all [BOp.apply, Val.num?]
  · obtain ⟨t, rfl⟩ := Val.str_of_fits hy
    obtain ⟨q, hq⟩ := Val.num_of_fits hx ha
    cases x <;> simp_all [BOp.apply, Val.num?]

theorem BOp.apply_lt_ne_sort {x y : Val} {a b : Rat} (hx : x.num? = some a) (hy : y.num? = some b) :
    BOp.apply .lt x y ≠ .error .sort := by
  cases x <;> cases y <;> simp_all [BOp.apply, Val.num?]

theorem BOp.apply_le_ne_sort {x y : Val} {a b : Rat} (hx : x.num? = some a) (hy : y.num? = some b) :
    BOp.apply .le x y ≠ .error .sort := by
  cases x <;> cases y <;> simp_all [BOp.apply, Val.num?]

theorem UOp.apply_neg_ne_sort {σ : ATy} {v : Val} {q : Rat} (hv : v.num? = some q) :
    UOp.apply (.neg σ) v ≠ .error .sort := by
  cases v <;> simp only [Val.num?, reduceCtorEq] at hv
  · simp only [UOp.apply]; exact checked_ne_sort _ _ _ _
  · cases σ <;> simp only [UOp.apply]
    · exact ratChecked_ne (by decide) (by decide)
    · intro h; cases h

theorem Val.check_ofRat_ne_sort (q : Rat) : Val.check Ty.num (Val.ofRat q) ≠ .error .sort := by
  unfold Val.ofRat
  split <;> (simp only [Val.check, Val.sameSort]; split <;> intro h <;> cases h)

theorem Val.check_num_int_ne_sort (n : Int) : Val.check Ty.num (.int n) ≠ .error .sort := by
  simp only [Val.check, Val.sameSort]; split <;> intro h <;> cases h

theorem allInts_length : (vs : List Val) → {ns : List Int} → allInts vs = some ns → ns.length = vs.length
  | [], ns, h => by simp only [allInts, Option.some.injEq] at h; subst h; rfl
  | .int n :: vs, ns, h => by
    simp only [allInts] at h
    cases h' : allInts vs with
    | none => rw [h'] at h; cases h
    | some ms => rw [h'] at h; cases h; simp [allInts_length vs h']
  | .bool _ :: _, _, h | .str _ :: _, _, h | .lit _ _ :: _, _, h | .rat _ :: _, _, h => by cases h

theorem filterMap_num_length : (vs : List Val) → (∀ v ∈ vs, v.num?.isSome = true) →
    (vs.filterMap Val.num?).length = vs.length
  | [], _ => rfl
  | v :: vs, h => by
    have hv := h v List.mem_cons_self
    have ih := filterMap_num_length vs (fun w hw => h w (List.mem_cons_of_mem _ hw))
    cases hq : v.num? with
    | none => rw [hq] at hv; cases hv
    | some q => simp [List.filterMap_cons, hq, ih]

/-- An aggregate of numbers does not fail with `sort` when it is a sum or has a value. -/
theorem AggOp.apply_ne_sort (op : AggOp) (vs : List Val) (hne : op = .sum ∨ vs ≠ [])
    (hnum : ∀ v ∈ vs, v.num?.isSome = true) : op.apply vs ≠ .error .sort := by
  unfold AggOp.apply
  split
  · rename_i ns hns
    have hl := allInts_length vs hns
    cases op <;> cases ns <;> simp only [AggOp.applyInt] <;>
      first
        | exact Val.check_num_int_ne_sort _
        | (exfalso; rcases hne with h | h
           · cases h
           · apply h; exact List.length_eq_zero_iff.mp (by simpa using hl.symm))
  · have hl := filterMap_num_length vs hnum
    generalize vs.filterMap Val.num? = ns at hl
    cases op <;> cases ns <;> simp only [AggOp.applyRat] <;>
      first
        | exact Val.check_ofRat_ne_sort _
        | (exfalso; rcases hne with h | h
           · cases h
           · apply h; exact List.length_eq_zero_iff.mp (by simpa using hl.symm))

theorem at?_ne_sort {β : Type} {l : List β} {i : Nat} (h : at? l i = .error .sort) : False := by
  unfold at? at h; split at h <;> cases h

theorem countIn_ne_sort {S : Sig} {snap : List MState} {name : String} :
    (g : List (Fin S.machines)) → countIn S snap name g ≠ .error .sort
  | [] => by simp [countIn]
  | m :: g => by
    simp only [countIn]
    cases h1 : at? snap m.val with
    | error e => intro h; injection h with h; subst h; exact at?_ne_sort h1
    | ok x =>
      simp only []
      cases h2 : at? (S.states m) x.ctrl with
      | error e => intro h; injection h with h; subst h; exact at?_ne_sort h2
      | ok nm =>
        simp only []
        cases h3 : countIn S snap name g with
        | error e => intro h; injection h with h; subst h; exact countIn_ne_sort g h3
        | ok k => intro h; cases h

theorem oneIn_ne_sort {S : Sig} {snap : List MState} :
    (g : List ((m : Fin S.machines) × Option (Fin (S.vars m).length))) → oneIn S snap g ≠ .error .sort
  | [] => by simp [oneIn]
  | p :: g => by
    simp only [oneIn]
    cases h1 : at? snap p.1.val with
    | error e => intro h; injection h with h; subst h; exact at?_ne_sort h1
    | ok x =>
      simp only []
      have h2 : oneAt S p.1 x p.2 ≠ .error .sort := by
        unfold oneAt; split
        · intro h; exact at?_ne_sort h
        · split
          · intro h; cases h
          · rename_i e he; intro h; injection h with h; subst h; exact at?_ne_sort he
      cases h3 : oneAt S p.1 x p.2 with
      | error e => intro h; injection h with h; subst h; exact h2 h3
      | ok v =>
        simp only []
        cases h4 : oneIn S snap g with
        | error e => intro h; injection h with h; subst h; exact oneIn_ne_sort g h4
        | ok vs => intro h; cases h

theorem intsIn_ok {S : Sig} {snap : List MState} (hs : S.Shaped snap) :
    (g : List ((m : Fin S.machines) × Fin (S.vars m).length)) →
    g.all (fun p => ((S.vars p.1).get p.2).isInt) = true →
      ∃ ns, intsIn snap g = .ok ns ∧ ns.length ≤ g.length ∧ ∀ v ∈ ns, v.num?.isSome = true
  | [], _ => ⟨[], rfl, Nat.le_refl _, fun _ h => by cases h⟩
  | p :: g, hg => by
    simp only [List.all_cons, Bool.and_eq_true] at hg
    obtain ⟨x, hx, hxs⟩ := hs.get p.1
    have hl : p.1.val < snap.length := by rw [hs.1]; exact p.1.isLt
    have hxe : snap[p.1.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    have hv : p.2.val < x.vars.length := by rw [hxs.2.1]; exact p.2.isLt
    have hfit := hxs.2.2 p.2.val hv p.2.isLt
    rw [← List.get_eq_getElem (l := S.vars p.1) (i := p.2)] at hfit
    obtain ⟨n, hn⟩ := Val.num_of_fits hfit hg.1
    obtain ⟨ns, hns, hlen, hnum⟩ := intsIn_ok hs g hg.2
    refine ⟨if x.live then x.vars[p.2.val] :: ns else ns, ?_, ?_, ?_⟩
    · simp only [intsIn, at?_of_lt hl, hxe, at?_of_lt hv, hn, hns]
    · split <;> simp <;> omega
    · intro v hv'
      split at hv'
      · rcases List.mem_cons.mp hv' with rfl | hv'
        · rw [hn]; rfl
        · exact hnum v hv'
      · exact hnum v hv'

theorem Val.check_int_ne_sort (lo hi n : Int) : Val.check (.int lo hi) (.int n) ≠ .error .sort := by
  simp only [Val.check, Val.sameSort]; split <;> intro h <;> cases h

theorem Ref.eval_ne_sort {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) :
    (r : Ref S me) → {τ : Ty} → r.ty? = some τ → r.eval cx ≠ .error .sort
  | .count g name, _, _ => by
    simp only [Ref.eval]
    cases h : countIn S cx.snap name g with
    | ok k => intro h'; cases h'
    | error e => simp only []; intro h'; injection h' with h'; subst h'; exact countIn_ne_sort g h
  | .agg op g, _, hty => by
    simp only [Ref.ty?] at hty
    split at hty
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hc
      obtain ⟨ns, hns, _, hnum⟩ := intsIn_ok hcx.1 g hc.1
      simp only [Ref.eval, hns]
      by_cases h0 : op = .sum ∨ ns ≠ []
      · exact AggOp.apply_ne_sort op ns h0 hnum
      · simp only [not_or, ne_eq, Decidable.not_not] at h0
        obtain ⟨hop, rfl⟩ := h0
        cases op with
        | sum => exact absurd rfl hop
        | min => simp [AggOp.apply, allInts, AggOp.applyInt]
        | max => simp [AggOp.apply, allInts, AggOp.applyInt]
    · cases hty
  | .own v, _, _ => by
    simp only [Ref.eval, at?]; split <;> intro h <;> cases h
  | .other m v, _, _ => by
    simp only [Ref.eval]
    cases h1 : at? cx.snap m.val with
    | error e => intro h; injection h with h; subst h; exact at?_ne_sort h1
    | ok ms => simp only []; intro h; exact at?_ne_sort h
  | .state m, _, _ => by
    simp only [Ref.eval]
    cases h1 : at? cx.snap m.val with
    | error e => intro h; injection h with h; subst h; exact at?_ne_sort h1
    | ok ms =>
      simp only []
      cases h2 : at? (S.states m) ms.ctrl with
      | error e => intro h; injection h with h; subst h; exact at?_ne_sort h2
      | ok nm => intro h; cases h
  | .field f τ, _, _ => by
    simp only [Ref.eval]
    repeat' split
    all_goals intro h; cases h
  | .time, _, _ => by simp [Ref.eval]
  | .absent _, _, _ => by simp [Ref.eval]
  | .res r q, _, _ => by
    simp only [Ref.eval]
    split
    · simp only [Val.check, Val.sameSort]; split <;> intro h <;> cases h
    · intro h; cases h
  | .one g _, _, _ => by
    simp only [Ref.eval]
    split
    all_goals first
      | (intro h; cases h; done)
      | (rename_i e he; intro h; injection h with h; subst h; exact oneIn_ne_sort g he)
  | .uniq g, _, _ => by
    simp only [Ref.eval]
    split
    all_goals first
      | (intro h; cases h; done)
      | (rename_i e he; intro h; injection h with h; subst h; exact oneIn_ne_sort g he)
  | .key _, _, _ => by
    simp only [Ref.eval]
    repeat' split
    all_goals intro h; cases h

theorem ne_sort_of {α β : Type} {x : Except Err α} {err : Err} (hx : x ≠ .error .sort)
    (h : x = .error err) : (Except.error err : Except Err β) ≠ .error .sort := by
  intro h'; injection h' with h'; subst h'; exact hx h

/-- **A well-typed expression does not fail with `sort`** in a typed context. -/
theorem Expr.eval_ne_sort {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) :
    (x : Expr S me) → {τ : Ty} → x.ty? = some τ → x.eval cx ≠ .error .sort
  | .val w, τ, hty => by simp [Expr.eval]
  | .ref r, τ, hty => by simp only [Expr.eval]; exact Ref.eval_ne_sort hcx r hty
  | .un (.neg σ) a, τ, hty => by
    simp only [Expr.ty?] at hty
    split at hty
    · rename_i υ hυ
      split at hty
      · rename_i hi
        simp only [Expr.eval]
        split
        · rename_i v hv
          obtain ⟨n, hn⟩ := Val.num_of_fits (Expr.eval_fits hcx a hυ hv) hi
          exact UOp.apply_neg_ne_sort hn
        · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx a hυ) hr
      · cases hty
    · cases hty
  | .un .not a, τ, hty => by
    simp only [Expr.ty?] at hty
    split at hty
    · rename_i hυ
      simp only [Expr.eval]
      split
      · rename_i v hv
        obtain ⟨b, rfl⟩ := Val.bool_of_fits (Expr.eval_fits hcx a hυ hv)
        intro h; cases h
      · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx a hυ) hr
    · cases hty
  | .bin op a b, τ, hty => by
    simp only [Expr.ty?] at hty
    split at hty
    · rename_i τa τb ha hb
      have iha := Expr.eval_ne_sort hcx a ha
      have ihb := Expr.eval_ne_sort hcx b hb
      have fa := fun {v} (hv : a.eval cx = .ok v) => Expr.eval_fits hcx a ha hv
      have fb := fun {v} (hv : b.eval cx = .ok v) => Expr.eval_fits hcx b hb hv
      cases op <;> simp only [BOp.ty?] at hty <;> simp only [Expr.eval]
      -- arithmetic, comparisons: both operands integers, or of comparable sorts
      iterate 5
        (split at hty
         · rename_i hc
           split
           · rename_i x y hx hy
             first
               | (simp only [Bool.and_eq_true] at hc
                  obtain ⟨n, hn⟩ := Val.num_of_fits (fa hx) hc.1
                  obtain ⟨m, hm⟩ := Val.num_of_fits (fb hy) hc.2
                  first
                    | exact BOp.apply_arith_ne_sort hn hm
                    | exact BOp.apply_lt_ne_sort hn hm
                    | exact BOp.apply_le_ne_sort hn hm)
               | (have hs := Val.sameSort_of_fits (fa hx) (fb hy) hc
                  simp only [BOp.apply, hs, ↓reduceIte]
                  intro h; cases h)
           all_goals (intro h; injection h with h; subst h; first | exact iha ‹_› | exact ihb ‹_›)
         · cases hty)
      case concat =>
        split at hty
        · rename_i hc
          split
          · rename_i x y hx hy
            exact BOp.apply_concat_ne_sort hc (fa hx) (fb hy)
          all_goals (intro h; injection h with h; subst h; first | exact iha ‹_› | exact ihb ‹_›)
        · cases hty
      -- `and`, `or`, `imp`: both operands Booleans
      all_goals
        split at hty
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          repeat' split
          all_goals first
            | (intro h; injection h with h; subst h; first | exact iha ‹_› | exact ihb ‹_›)
            | (intro h; cases h; rename_i hne hv; obtain ⟨q, rfl⟩ := Val.bool_of_fits (fb hv); exact hne q rfl)
            | (intro h; cases h; rename_i hf ht hv; obtain ⟨q, rfl⟩ := Val.bool_of_fits (fa hv); cases q <;> simp_all)
            | (intro h; cases h)
        · cases hty
    · cases hty


/-! #### Well-formed systems do not fail with `sort` -/

theorem Val.check_ne_sort {τ υ : Ty} {v : Val} (hv : v.fits υ = true) (hc : υ.comparable τ = true) :
    Val.check τ v ≠ .error .sort := by
  unfold Val.check
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · rename_i hs
      exfalso; apply hs
      cases v <;> cases τ <;> cases υ <;> simp_all [Val.fits, Ty.comparable, Val.sameSort]

theorem evalPayload_ne_sort {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) :
    (pl : List (Nat × Expr S me)) → pl.all (fun p => p.2.ty?.isSome) = true →
    evalPayload cx pl ≠ .error .sort
  | [], _ => by simp [evalPayload]
  | (f, x) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨τ, hτ⟩, hrest⟩ := h
    simp only [evalPayload]
    split
    · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx x hτ) hr
    · split
      · rename_i err hr; exact ne_sort_of (evalPayload_ne_sort hcx rest hrest) hr
      · intro h; cases h

theorem sizeOfE_ne_sort {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) (ev : Nat)
    (chk : Bool) : (sz : Option (Expr S me)) → sz.all (fun x => x.ty?.isSome) = true →
    sizeOfE cx ev chk sz ≠ .error .sort
  | none, _ => by simp [sizeOfE]
  | some x, h => by
    simp only [Option.all_some, Option.isSome_iff_exists] at h
    obtain ⟨τ, hτ⟩ := h
    simp only [sizeOfE]
    split
    · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx x hτ) hr
    · intro h; cases sizeOfVal_err (n := 0) h

theorem Delay.eval_ne_sort {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) (name : Nat) :
    (d : Delay S me) → d.wt = true → d.eval cx name ≠ .error .sort
  | .fixed _, _ => by simp [Delay.eval]
  | .expr x _, h => by
    simp only [Delay.wt, Option.isSome_iff_exists] at h
    obtain ⟨τ, hτ⟩ := h
    simp only [Delay.eval]
    split
    · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx x hτ) hr
    · intro h; rcases delayVal_err h with h | h <;> cases h

theorem maxSafe_of_lt {t : Nat} (h : t < timeLimit) : (t : Int) ≤ maxSafe := by
  simp only [timeLimit] at h; simp only [maxSafe]; omega

theorem runEffects_ne_sort {S : Sig} {me : Fin S.machines} {c : Cfg} {e : Entry}
    (hsnap : S.Shaped c.machines) (ht : (c.time : Int) ≤ maxSafe) :
    (effs : List (Effect S me)) → (∀ f ∈ effs, f.wt = true) → (own : MState) →
    VarsFit (S.vars me) own.vars → runEffects c e effs own ≠ .error .sort
  | [], _, own, _ => by simp [runEffects]
  | .set v rhs :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt] at hwt
    split at hwt
    · rename_i υ hυ
      have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
      simp only [runEffects]
      split
      · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx rhs hυ) hr
      · rename_i x hx
        split
        · rename_i err hr
          exact ne_sort_of (Val.check_ne_sort (Expr.eval_fits hcx rhs hυ hx) hwt) hr
        · rename_i x' hx'
          split
          · have hfx := Val.check_fits hx'
            rw [List.get_eq_getElem] at hfx
            exact runEffects_ne_sort hsnap ht rest hrest _ (hf.set v.isLt hfx)
          · intro h; cases h
    · cases hwt
  | .emit ev after pl :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt] at hwt
    have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
    simp only [runEffects]
    split
    · intro h; cases h
    · split
      · rename_i err hr; exact ne_sort_of (evalPayload_ne_sort hcx pl hwt) hr
      · split
        · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
        · intro h; cases h
  | .timer n after ev pl :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt, Bool.and_eq_true] at hwt
    have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_sort_of (Delay.eval_ne_sort hcx n after hwt.1) hr
    split
    · intro h; cases h
    · split
      · rename_i err hr; exact ne_sort_of (evalPayload_ne_sort hcx pl hwt.2) hr
      · split
        · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
        · intro h; cases h
  | .cancel n :: rest, hw, own, hf => by
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
    · intro h; cases h
  | .reply ev after pl :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt] at hwt
    have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
    simp only [runEffects]
    split
    · intro h; cases h
    · split
      · rename_i err hr; exact ne_sort_of (evalPayload_ne_sort hcx pl hwt) hr
      · split
        · intro h; cases h
        · split
          · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
          · intro h; cases h
  | .request _ _ _ _ _ _ _ _ pl :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt] at hwt
    have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_sort_of (evalPayload_ne_sort hcx pl hwt) hr
    · split
      · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
      · intro h; cases h
  | .release _ _ _ :: rest, hw, own, hf => by
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
    · intro h; cases h
  | .send ev _ _ _ sz chk pl :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt, Bool.and_eq_true] at hwt
    have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_sort_of (sizeOfE_ne_sort hcx ev chk sz hwt.1) hr
    · split
      · rename_i err hr; exact ne_sort_of (evalPayload_ne_sort hcx pl hwt.2) hr
      · split
        · rename_i err hr; intro h; injection h with h; subst h; cases replyTo_err hr
        · split
          · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
          · intro h; cases h

/-- Every transition of the system is well-typed. -/
def Sys.TransWT (sys : Sys) : Prop := ∀ m, ∀ t ∈ sys.trans m, Trans.wt t = true

theorem phase2_ne_sort {sys : Sys} {c : Cfg} {e : Entry} (hwt : sys.TransWT)
    (hsnap : sys.sig.Shaped c.machines) (ht : (c.time : Int) ≤ maxSafe) :
    (ws : List (Winner sys)) → (ms : List MState) → sys.sig.Shaped ms →
    phase2 sys c e ws ms ≠ .error .sort
  | [], ms, _ => by simp [phase2]
  | w :: ws, ms, hs => by
    obtain ⟨own, ho, hown⟩ := hs.get w.mach
    have htw := hwt w.mach _ (List.get_mem _ w.idx)
    simp only [Trans.wt, Bool.and_eq_true, List.all_eq_true] at htw
    simp only [phase2, ho]
    split
    · rename_i err hr
      refine ne_sort_of ?_ hr
      simp only [fireOne]
      split
      · rename_i err' hr'; exact ne_sort_of (runEffects_ne_sort hsnap ht _ htw.2 own hown.2) hr'
      · intro h; cases h
    · rename_i st out hf
      split
      · rename_i err hr
        exact ne_sort_of (phase2_ne_sort hwt hsnap ht ws _ (hs.set (fireOne_shaped (r := (st, out)) hown hf))) hr
      · intro h; cases h

theorem scan_ne_sort {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    {m : Fin sys.sig.machines} {own : MState} (hwt : sys.TransWT)
    (hcx : (ctxOf c e own).Typed sys.sig m) :
    (is : List (Fin (sys.trans m).length)) → scan sys act c e m own is ≠ .error .sort
  | [] => by simp [scan]
  | i :: is => by
    have ih := scan_ne_sort (act := act) hwt hcx is
    have htw := hwt m _ (List.get_mem _ i)
    simp only [Trans.wt, Bool.and_eq_true, beq_iff_eq] at htw
    simp only [scan]
    split
    · split
      · exact ih
      · split
        · split
          · exact ih
          · intro h; cases h
        · exact ih
        · rename_i v hne₁ hne₂ hv
          exfalso
          obtain ⟨b, rfl⟩ := Val.bool_of_fits (Expr.eval_fits hcx _ htw.1 hv)
          cases b
          · exact hne₂ rfl
          · exact hne₁ rfl
        · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx _ htw.1) hr
    · exact ih

theorem winnersOf_ne_sort {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    (hwt : sys.TransWT) (hsnap : sys.sig.Shaped c.machines) (ht : (c.time : Int) ≤ maxSafe) :
    (ms : List (Fin sys.sig.machines)) → winnersOf sys act c e ms ≠ .error .sort
  | [] => by simp [winnersOf]
  | m :: ms => by
    obtain ⟨own, ho, hown⟩ := hsnap.get m
    have hl : m.val < c.machines.length := by rw [hsnap.1]; exact m.isLt
    have hoe : c.machines[m.val] = own := by
      rw [List.getElem?_eq_getElem hl] at ho; exact Option.some.inj ho
    have hcx : (ctxOf c e own).Typed sys.sig m := ⟨hsnap, hown.2, ht⟩
    simp only [winnersOf, choose, at?_of_lt hl, hoe]
    split
    · rename_i err hr
      split at hr
      · rename_i err' hr'; cases hr; exact ne_sort_of (scan_ne_sort hwt hcx _) hr'
      · cases hr
      · cases hr
    · split
      · rename_i err hr; exact ne_sort_of (winnersOf_ne_sort hwt hsnap ht ms) hr
      · intro h; cases h

theorem WF.transWT {sys : Sys} (h : sys.WF) : sys.TransWT := fun m => WF.trans h m

/-- **No step of a well-formed system fails with `sort`** from a shaped configuration whose
times are in order and below `2^53`. -/
theorem deliver_ne_sort {sys : Sys} (hwf : sys.WF) {mask : List Bool} {c : Cfg} (hs : c.Shaped sys)
    (ht : c.TimeOK) (k : Nat) (wds : List Nat) : deliverAt sys mask c k wds ≠ some (.error .sort) := by
  intro h
  obtain ⟨e, he, _, hf⟩ := deliver_error_form h
  have hel : e.time < timeLimit := (ht.2 e (List.mem_of_getElem? he)).2
  rcases hf with hf | ⟨_, hr | hr⟩ | ⟨c1, e1, hfr, he1, ⟨act, hw⟩ | ⟨ws, hp⟩⟩
  · exact hf.ne_sort rfl
  · cases hr
  · cases hr
  · have hte : ((c1.popP (sys.active mask) sys.sig.machines k e1).time : Int) ≤ maxSafe := by
      have : (c1.popP (sys.active mask) sys.sig.machines k e1).time = e.time := by rw [he1]; rfl
      rw [this]; exact maxSafe_of_lt hel
    exact winnersOf_ne_sort (c := c1.popP (sys.active mask) sys.sig.machines k e1) (WF.transWT hwf) (hfr.shaped hs) hte _ hw
  · have hte : ((c1.popP (sys.active mask) sys.sig.machines k e1).time : Int) ≤ maxSafe := by
      have : (c1.popP (sys.active mask) sys.sig.machines k e1).time = e.time := by rw [he1]; rfl
      rw [this]; exact maxSafe_of_lt hel
    exact phase2_ne_sort (c := c1.popP (sys.active mask) sys.sig.machines k e1) (WF.transWT hwf) (hfr.shaped hs) hte ws c1.machines (hfr.shaped hs) hp

/-- **`sort` is unreachable in a well-formed system**: no step from a reachable configuration fails
with `sort`. -/
theorem sort_unreachable (sys : Sys) (hwf : sys.WF) {m : List Bool} {c : Cfg}
    (hr : (Sys.lts sys).Reach (.run m c)) (l : Label) : deliver sys m c l ≠ some (.error .sort) := by
  intro hd
  unfold deliver at hd
  split at hd
  · split at hd
    · cases hd
    · exact deliver_ne_sort (sys := sys.resolve l.draws) (resolve_wf hwf l.draws)
        (shaped_invariant sys (WF.shaped hwf) _ hr) (time_invariant sys (WF.timesOK hwf) _ hr) _ _ hd
  · cases hd

/-- **A well-formed system reaches no state of the wrong shape**, with no bound on runs. -/
theorem wf_shaped_invariant (sys : Sys) (hwf : sys.WF) :
    (Sys.lts sys).Invariant (fun s => s.Shaped sys) :=
  shaped_invariant sys (WF.shaped hwf)

theorem mapM_congr_opt {α β : Type} (f g : α → Option β) : ∀ l : List α, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons]
    rw [h x List.mem_cons_self, mapM_congr_opt f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- The parallel reading of phase 2. -/
def parUpd (sys : Sys) (c : Cfg) (e : Entry) (ms : List MState) (w : Winner sys) : Option (Nat × MState) :=
  (ms[w.mach.val]?).bind fun o => ((fireOne sys c e w o).toOption).map (fun r => (w.mach.val, r.1))

theorem phase2_eq_par_from {sys : Sys} {c : Cfg} {e : Entry} :
    (ws : List (Winner sys)) → (ms : List MState) → (ws.map (·.mach)).Nodup →
    machinesAfter (phase2 sys c e ws ms) =
      (ws.mapM (parUpd sys c e ms)).map (fun upd => upd.foldl (fun ms p => ms.set p.1 p.2) ms)
  | [], ms, _ => by simp [phase2, machinesAfter, Except.toOption]
  | w :: ws, ms, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    cases hms : ms[w.mach.val]? with
    | none => simp [phase2, machinesAfter, Except.toOption, parUpd, hms]
    | some own =>
      cases hf : fireOne sys c e w own with
      | error err => simp [phase2, machinesAfter, Except.toOption, parUpd, hms, hf]
      | ok r =>
        obtain ⟨st, out⟩ := r
        rw [machinesAfter_cons_ok hms hf, phase2_eq_par_from ws (ms.set w.mach.val st) hnd'.2]
        have hcongr : ws.mapM (parUpd sys c e (ms.set w.mach.val st)) = ws.mapM (parUpd sys c e ms) := by
          apply mapM_congr_opt
          intro x hx
          have hne : x.mach.val ≠ w.mach.val := by
            intro h
            apply hnd'.1
            exact List.mem_map.mpr ⟨x, hx, Fin.ext h⟩
          simp only [parUpd, List.getElem?_set_ne (Ne.symm hne)]
        rw [hcongr]
        simp only [List.mapM_cons, parUpd, hms, hf, Option.bind_some, Except.toOption, Option.map_some]
        cases ws.mapM (parUpd sys c e ms) <;> simp

/-- **Phase 2 is a parallel step** (review-M2.1, finding 5): when the winners are on distinct
machines, the machines after phase 2 are the starting machines with every winner's result written
at its machine, each winner having fired from the starting machine and the snapshot, in no
particular order. -/
theorem phase2_eq_par {sys : Sys} {c : Cfg} {e : Entry} {ws : List (Winner sys)}
    (h : (ws.map (·.mach)).Nodup) :
    machinesAfter (phase2 sys c e ws c.machines) =
      (ws.mapM (fun w => (c.machines[w.mach.val]?).bind fun o =>
          ((fireOne sys c e w o).toOption).map (fun r => (w.mach.val, r.1)))).map
        (fun upd => upd.foldl (fun ms p => ms.set p.1 p.2) c.machines) :=
  phase2_eq_par_from ws c.machines h

end Exegra.Core.Behav
