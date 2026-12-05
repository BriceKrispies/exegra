import Exegra.Expr
import Exegra.Input
import Exegra.Trace
import Exegra.Random
import Exegra.Resource
import Exegra.Workload

/-!
The format-2 input: the helpers every format-2 module shares (`dedup`, `compile`) and the
decoded input's types (`Input`, behaviours, faults, routes, workloads). Format2.lean imports every
V2 module of the legacy interpreter; the calculus path (Format2B.lean, `V2/B/*`) reads these types too.
-/

namespace Exegra

/-- Remove repeats, keeping first occurrences. -/
def dedup (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def lookupNat (xs : List (String × Nat)) (k : String) : Option Nat :=
  (xs.find? (·.1 == k)).map (·.2)

def lookupSeq (xs : List (Nat × List String)) (k : Nat) : Option (List String) :=
  (xs.find? (·.1 == k)).map (·.2)

/-- Parse an expression; a parse error is reported with its source. -/
def compile (src : String) : Except String Ast :=
  match parseExpr src with
  | .ok a => .ok a
  | .error e => .error s!"Expression \"{src}\": {e}"

end Exegra

namespace Exegra.V2

open Exegra.Res (ResourceDecl ClassDecl Req Hold RState)

/-! ## Input -/

/-- An integer distribution. -/
inductive Dist where
  | fixed (v : Nat)
  | uniform (lo hi : Nat)
  | table (points : List (Nat × Nat))
  | choice (values : List Nat)
  deriving Inhabited

def Dist.draws : Dist → Bool
  | .fixed _ => false
  | .choice _ => false
  | _ => true

inductive Instances where
  | single
  | count (n : Nat)
  | keyed (field : String) (max : Nat)
  deriving Inhabited

/-- The size of a message sent over a link: none (0), an expression, or a distribution. -/
inductive SizeIn where
  | none
  | expr (src : String)
  | dist (d : Dist)
  deriving Inhabited

/-- The delay of a timer: a distribution, or `{expr, scale}`, an expression of a whole number
evaluated when the timer is set, times `scale` base units. -/
inductive DelayIn where
  | dist (d : Dist)
  | expr (src : String) (scale : Nat)
  deriving Inhabited

def DelayIn.draws : DelayIn → Bool
  | .dist d => d.draws
  | .expr .. => false

/-- The units of a `use`, `acquire` or `release`: a literal, or an expression evaluated when the
effect runs, whose value must be a whole number in `[1, 2^32)` (`docs/fidelity.md`, "Computed
resource units"). -/
inductive UnitsIn where
  | lit (n : Nat)
  | expr (src : String)
  deriving Inhabited

inductive Effect where
  | set (varName : String) (to : Option Value)
  | sample (varName : String) (d : Dist)
  | emit (event : String) (after : Dist) (payload : List (String × Value)) (reply : Bool)
  | request (kind : Res.ReqKind) (res : String) (cls : Option String) (units : UnitsIn) (demand : Dist)
      (thenEv : String) (refused : Option String) (payload : List (String × Value))
  | release (res : String) (cls : Option String) (units : UnitsIn)
  /-- An emit sent over a link (`via`), with its size; `fanout` sends one message per receiver
  instance. -/
  | send (event : String) (size : SizeIn) (payload : List (String × Value)) (reply : Bool)
      (via : String) (fanout : Bool)
  /-- `{timer, after, emit, payload}`: (re)set a named timer of the firing instance. -/
  | timer (name : String) (after : DelayIn) (event : String) (payload : List (String × Value))
  | cancel (name : String)
  | malformed
  deriving Inhabited

structure TransitionIn where
  id : String
  source : String
  target : String
  on : String
  guard : Option String
  effects : List Effect
  faultOnly : Bool
  deriving Inhabited

structure BehaviorIn where
  id : String
  subject : Option String
  initial : String
  variables : List VariableIn
  transitions : List TransitionIn
  instances : Instances
  /-- The declared types of the references its expressions read (`types`, WG-4902). -/
  types : List (String × STy) := []
  deriving Inhabited

/-- A link (WG-4729): transfer at `bandwidth` bytes per second through a FIFO queue, then a
propagation latency. -/
structure LinkIn where
  id : String
  source : String
  target : String
  latency : Dist
  bandwidth : Option Nat
  queueBound : Option Nat
  ordered : Bool
  fanout : Bool
  deriving Inhabited

structure RouteIn where
  event : String
  behavior : String
  rby : String
  field : Option String
  resource : Option String
  deriving Inhabited

structure FaultIn where
  id : String
  kind : Option String
  event : Option String
  transition : Option String
  occurrence : Occurrence
  delayBy : Nat
  injectAt : Nat
  payload : Value
  /-- `window {at, until?}`: the fault acts only on heads whose time is in `[at, until)`. -/
  window : Option (Nat × Option Nat) := none
  resource : Option String := none
  cls : Option String := none
  capacity : Nat := 0
  limit : Nat := 0
  num : Nat := 1
  den : Nat := 1
  /-- `replace-demand`: the behavior and effect index of the `use`, and the new demand. -/
  behavior : Option String := none
  effect : Nat := 0
  demand : Dist := .fixed 0
  /-- `crash-instance`: the instance (an index, or a key), when it stops, when it restarts, and the
  event broadcast when it stops. -/
  inst : Value := .null
  crashAt : Nat := 0
  restartAfter : Option Dist := none
  notify : Option String := none
  /-- `crash-node`: the node, and the instances on it (a behavior and an instance, or every instance of
  the behavior when the crash happens). -/
  node : Option String := none
  members : List (String × Option Value) := []
  /-- `clock-skew`: the instance's clock reads `⌊t · num / den⌋ + offset` (not below 0); `num`/`den` is its
  rate (fields shared with `scale-demand`). -/
  offset : Int := 0
  deriving Inhabited

def FaultIn.isKind (f : FaultIn) (k : String) : Bool := f.kind == some k

def FaultIn.isCrash (f : FaultIn) : Bool := f.isKind "crash-instance" || f.isKind "crash-node"

/-- A format-1 fault kind with a window acts only on heads whose time lies in it. -/
def FaultIn.actsAt (f : FaultIn) (t : Nat) : Bool :=
  match f.window with
  | none => true
  | some (a, u) => decide (a ≤ t) && (u.all fun u => decide (t < u))

def resourceKinds : List String :=
  ["set-capacity", "set-class-limit", "collapse-classes", "scale-demand", "replace-demand"]

def FaultIn.isResourceKind (f : FaultIn) : Bool := (f.kind.map resourceKinds.contains).getD false

structure StepIn where
  time : Nat
  event : String
  payload : Value
  target : Option (String × Value)
  deriving Inhabited

structure ScenarioIn where
  id : String
  steps : List StepIn
  faults : List String
  stepLimit : Nat
  seed : Option UInt64
  horizon : Option Nat
  warmup : Option Nat
  stopAt : Option Nat
  output : String
  deriving Inhabited

/-- A generated payload field of a workload. -/
inductive PField where
  | lit (v : Value)
  | sample (d : Dist)
  | choose (values : List Value) (weights : List Nat)
  | counter
  deriving Inhabited

structure ClientsIn where
  count : Nat
  roundRobin : Bool
  deriving Inhabited

inductive WKind where
  | open_ | closed | population
  deriving Inhabited, DecidableEq

/-- A workload (WG-4715): open, closed or a population. A population's `event` is its start event. -/
structure WorkloadIn where
  id : String
  event : String
  poisson : Bool
  phases : List Work.Phase
  period : Option Nat
  batch : Dist
  clients : Option ClientsIn
  legitimate : Bool
  maxArrivals : Option Nat
  payload : List (String × PField)
  requestField : String
  clientField : String
  addressField : String
  kind : WKind := .open_
  /-- Closed: the number of clients; population: the number of client instances. -/
  population : Nat := 0
  think : Dist := .fixed 0
  /-- Closed: the start offset of each client; population: `start.at`. -/
  start : Dist := .fixed 0
  reply : String := ""
  timeout : Option Nat := none
  /-- Population: the client behavior. -/
  behavior : String := ""
  /-- `clients.addresses.groupSize`: users grouped onto addresses. -/
  groupSize : Option Dist := none
  deriving Inhabited

/-- A request class: `{id, start: {event, workload?}, key, ends: [{event, outcome}]}`. -/
structure ReqClassIn where
  id : String
  startEvent : String
  startWorkload : Option String
  key : String
  ends : List (String × String)
  deriving Inhabited

structure Input where
  unit : String
  perSecond : Option Nat
  scenario : ScenarioIn
  behaviors : List BehaviorIn
  events : List String
  faults : List FaultIn
  routes : List RouteIn
  resources : List ResourceDecl
  links : List LinkIn := []
  workloads : List WorkloadIn := []
  unitExp : List (Nat × Nat) := []
  /-- The quantiles of the measured outputs, as exact fractions; `none` when no metrics are asked. -/
  metrics : Option (List (String × Nat × Nat)) := none
  /-- `metrics.series.bucket`. -/
  series : Option Nat := none
  /-- `metrics.windows`: extra `[from, until)` windows measured over the same run. -/
  windows : List (Nat × Nat) := []
  requests : List ReqClassIn := []
  /-- The resources with wake handoff (`handoff.wake`), each with its wake-up delay. -/
  wakes : List (String × Dist) := []
  deriving Inhabited

/-- Whether the run reports measured outputs. -/
def Input.measures (i : Input) : Bool :=
  i.metrics.isSome || i.scenario.output == "metrics" || !i.requests.isEmpty

end Exegra.V2
