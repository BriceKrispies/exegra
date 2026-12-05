import Exegra.Core.LTS
import Exegra.Resource
import Exegra.Number

/-! Sorts, values, arithmetic, the world of resources, signatures, expressions, configurations and static typing of the behaviour calculus. -/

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
  /-- The computed units of a request or release of resource `res` are `v`, not a whole number in
  `[1, 2^32)` (format 2: "Effect units of … evaluated to …", `V2/Effects.lean` `unitsVal`). -/
  | units (res : Nat) (v : Val)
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

/-- The first value of a distribution's support (`0` when it has none), computed without building
the support: a draw that is not made takes it, every step, and the support of `uniform 0 1000000` is a
million values (docs/fidelity-worked-example.md: that list was 40 MB of a single run's heap).
`Dist.first_eq` proves it is `d.support.headD 0`. -/
def Dist.first : Dist → Nat
  | .fixed v => v
  | .choice vs => vs.headD 0
  | .uniform lo hi => if lo ≤ hi then lo else 0
  | .table pts =>
    match pts.map Prod.snd with
    | [] => 0
    | x :: xs => if xs.foldl min x ≤ xs.foldl max x then xs.foldl min x else 0

theorem Dist.first_eq (d : Dist) : d.first = d.support.headD 0 := by
  cases d with
  | fixed v => rfl
  | choice vs => rfl
  | uniform lo hi =>
    simp only [Dist.first, Dist.support]
    split
    · rename_i h
      obtain ⟨n, hn⟩ : ∃ n, hi + 1 - lo = n + 1 := ⟨hi - lo, by omega⟩
      rw [hn, List.range'_succ]; rfl
    · rename_i h
      have : hi + 1 - lo = 0 := by omega
      rw [this]; rfl
  | table pts =>
    simp only [Dist.first, Dist.support]
    split
    · rfl
    · rename_i x xs _
      split
      · rename_i h
        obtain ⟨n, hn⟩ : ∃ n, xs.foldl max x + 1 - xs.foldl min x = n + 1 :=
          ⟨xs.foldl max x - xs.foldl min x, by omega⟩
        rw [hn, List.range'_succ]; rfl
      · rename_i h
        have : xs.foldl max x + 1 - xs.foldl min x = 0 := by omega
        rw [this]; rfl

/-- Whether `v` is in a distribution's support, decided without building it (`Dist.supportMem_iff`):
a step checks every draw this way, and `List` membership built the whole support first. -/
def Dist.supportMem (d : Dist) (v : Nat) : Bool :=
  match d with
  | .fixed w => v == w
  | .choice vs => vs.contains v
  | .uniform lo hi => decide (lo ≤ v ∧ v ≤ hi)
  | .table pts =>
    match pts.map Prod.snd with
    | [] => false
    | x :: xs => decide (xs.foldl min x ≤ v ∧ v ≤ xs.foldl max x)

theorem Dist.supportMem_iff (d : Dist) (v : Nat) : d.supportMem v = true ↔ v ∈ d.support := by
  cases d with
  | fixed w => simp [Dist.supportMem, Dist.support]
  | choice vs => simp [Dist.supportMem, Dist.support]
  | uniform lo hi =>
    simp only [Dist.supportMem, Dist.support, decide_eq_true_eq, List.mem_range'_1]
    omega
  | table pts =>
    simp only [Dist.supportMem, Dist.support]
    split
    · simp
    · simp only [decide_eq_true_eq, List.mem_range'_1]
      omega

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

end Exegra.Core.Behav
