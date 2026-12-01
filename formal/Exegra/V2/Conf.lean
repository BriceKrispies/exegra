import Exegra.V2.Input

/-!
The legacy interpreter's state: the static environment (`Env`, `envOf`), the configuration
(`Addr`, `Entry`, `Machine`, `Conf`), the step records, draws and expression evaluation (`evalIn`,
guards). The calculus path (`V2/B/*`) encodes its states as these `Conf`, `Entry` and record types
and words its error messages with these evaluators.
-/

namespace Exegra.V2

open Exegra.Res (ResourceDecl ClassDecl Req Hold RState)

/-! ## Static environment -/

def Input.behavior? (i : Input) (id : String) : Option BehaviorIn :=
  if i.events.contains id && !(i.behaviors.any (·.id == id)) then none
  else i.behaviors.find? (·.id == id)

def Input.isEvent (i : Input) (id : String) : Bool :=
  i.events.contains id && !(i.behaviors.any (·.id == id)) && !(i.faults.any (·.id == id)) &&
    i.scenario.id != id

def Input.fault? (i : Input) (id : String) : Option FaultIn := i.faults.find? (·.id == id)

def Input.resource? (i : Input) (id : String) : Option ResourceDecl := i.resources.find? (·.id == id)

/-- The wake-up delay of a resource with wake handoff; `none` for immediate handoff. -/
def Input.wake? (i : Input) (id : String) : Option Dist := (i.wakes.find? (·.1 == id)).map (·.2)

def Input.route? (i : Input) (ev b : String) : Option RouteIn :=
  i.routes.find? fun r => r.event == ev && r.behavior == b

/-- The class index of an effect's `class` (the only class when omitted). -/
def classIndex (d : ResourceDecl) : Option String → Option Nat
  | some c => d.classes.findIdx? (·.id == c)
  | none => if d.classes.length == 1 then some 0 else none

structure Env where
  input : Input
  behaviors : List BehaviorIn
  faultIds : List String
  faults : List FaultIn

def envOf (i : Input) : Env where
  input := i
  behaviors := i.behaviors
  faultIds := dedup i.scenario.faults
  faults := (dedup i.scenario.faults).filterMap i.fault?

/-! ## Configuration -/

/-- An instance address. -/
structure Addr where
  behavior : String
  inst : Value
  incarnation : Nat
  deriving Inhabited

inductive Src where
  | scenario (step : Nat)
  | fault (fault : String)
  | transition (transition behavior : String)
  | resource (res : String) (request : Nat) (outcome : String)
  | arrival (workload : String) (n : Nat) (client : Option String)
  /-- A closed client's timeout for its request `n`. -/
  | clientTimeout (workload : String) (n : Nat) (client : String)
  | timer (behavior : String) (inst : Value) (timer : String)
  | link (link : String) (message : Nat)
  deriving Inhabited

/-- What a request needs to be answered. -/
structure ReqInfo where
  requester : Addr
  requesterKey : String
  thenEv : String
  refused : Option String
  payload : List (String × Value)
  demand : Dist
  stream : String
  deriving Inhabited

inductive EntryKind where
  | event
  | serviceDone (res : String) (r : Req String ReqInfo) (waited served : Nat)
  | waitTimeout (res : String) (request : Nat)
  /-- Wake handoff: the woken waiter `request` of resource `res` tries again. -/
  | wake (res : String) (request : Nat)
  /-- A closed client gives up on its request `n`. -/
  | clientTimeout (workload : String) (client : Nat) (n : Nat)
  /-- The transfer of message `msg` on queue `key` of link `link` ends. -/
  | linkDone (link key : String) (msg : Nat)
  /-- A windowed fault starts (`on`) or ends acting. -/
  | faultEdge (fault : String) (on : Bool)
  /-- A `crash-instance` fault stops its instance. -/
  | crash (fault : String)
  /-- The restart of a crashed instance, at the incarnation its crash set. -/
  | restart (fault behavior : String) (inst : Value) (incarnation : Nat)
  deriving Inhabited

structure Entry where
  seq : Nat
  time : Nat
  scheduledAt : Nat
  event : String
  payload : Value
  source : Src
  kind : EntryKind
  target : Option Addr
  sender : Option Addr
  /-- The routed instances, decided when first taken as head. -/
  routes : Option (List (String × Value))
  /-- The instant number, on the original first entry of an arrival instant only. -/
  first : Option Nat := none
  /-- The timer id `<machine key>/<name>` of a timer firing (kept by delayed copies). -/
  timer : Option String := none
  /-- On a delayed copy: the sequence number of the original entry. -/
  copyOf : Option Nat := none
  /-- The incarnation of each routed instance, decided with the routes. -/
  routeIncs : List (String × Nat) := []
  deriving Inhabited

/-- A message on a link. -/
structure Msg where
  id : Nat
  event : String
  payload : Value
  size : Nat
  sentAt : Nat
  target : Option Addr
  sender : Option Addr
  deriving Inhabited

/-- A link's transfer queue (one per link, or per receiver with fan-out). -/
structure LQueue where
  inTransfer : Option Msg := none
  waiting : List Msg := []
  lastDelivery : Option Nat := none
  deriving Inhabited

/-- The state of an open workload: instants and arrival entries created so far, and where its
schedule is. -/
structure WState where
  instants : Nat
  arrivals : Nat
  cursor : Work.Cursor
  /-- Closed: per client, the number of its outstanding request (`none` while thinking or done). -/
  clients : List (Option Nat) := []
  /-- With `addresses`: the group size of each address, in address order. -/
  groups : List Nat := []
  deriving Inhabited

structure Conf where
  time : Nat
  machines : List (String × Machine)
  /-- Behavior id ↦ its instances, in index or creation order. -/
  insts : List (String × List Value)
  pending : List Entry
  resources : List (String × RState String ReqInfo)
  routeCounters : List (String × Nat)
  streams : List (String × Nat)
  workloads : List (String × WState) := []
  /-- Link queues by (link, queue key), in creation order; the key is `""`, or the receiver's
  machine key with fan-out. -/
  lqueues : List ((String × String) × LQueue) := []
  /-- The windowed faults acting now, in `faults` order. -/
  active : List String := []
  /-- `crash-instance`: the machine keys of the instances that are down, in crash order; each
  instance's incarnation (0 when absent), raised at each crash; the fault of its last crash. -/
  down : List String := []
  incs : List (String × Nat) := []
  crashedBy : List (String × String) := []
  deriving Inhabited

def Conf.incOf (c : Conf) (k : String) : Nat := ((c.incs.find? (·.1 == k)).map (·.2)).getD 0
def Conf.isDown (c : Conf) (k : String) : Bool := c.down.contains k
def Conf.crashOf (c : Conf) (k : String) : String := ((c.crashedBy.find? (·.1 == k)).map (·.2)).getD ""

def Conf.lqueue (c : Conf) (l k : String) : LQueue :=
  ((c.lqueues.find? (·.1 == (l, k))).map (·.2)).getD {}

def Conf.setLQueue (c : Conf) (l k : String) (q : LQueue) : Conf :=
  if c.lqueues.any (·.1 == (l, k)) then
    { c with lqueues := c.lqueues.map fun (lk, x) => if lk == (l, k) then (lk, q) else (lk, x) }
  else { c with lqueues := c.lqueues ++ [((l, k), q)] }

instance : Inhabited (RState String ReqInfo) := ⟨{ capacity := 0, holds := [], waiting := [] }⟩

def Conf.machine? (c : Conf) (k : String) : Option Machine := (c.machines.find? (·.1 == k)).map (·.2)

def Conf.setMachine (c : Conf) (k : String) (m : Machine) : Conf :=
  if c.machines.any (·.1 == k) then
    { c with machines := c.machines.map fun (k', x) => if k' == k then (k', m) else (k', x) }
  else { c with machines := c.machines ++ [(k, m)] }

def Conf.instsOf (c : Conf) (b : String) : List Value := ((c.insts.find? (·.1 == b)).map (·.2)).getD []

def Conf.resource? (c : Conf) (r : String) : Option (RState String ReqInfo) :=
  (c.resources.find? (·.1 == r)).map (·.2)

def Conf.setResource (c : Conf) (r : String) (s : RState String ReqInfo) : Conf :=
  { c with resources := c.resources.map fun (k, x) => if k == r then (k, s) else (k, x) }

def lookup (xs : List (String × Nat)) (k : String) : Nat := ((xs.find? (·.1 == k)).map (·.2)).getD 0

def bump (xs : List (String × Nat)) (k : String) : List (String × Nat) :=
  if xs.any (·.1 == k) then xs.map fun (k', n) => if k' == k then (k', n + 1) else (k', n)
  else xs ++ [(k, 1)]

/-- The machine key of an instance. -/
def machineKey (b : BehaviorIn) (inst : Value) : String :=
  match b.instances with
  | .single => b.id
  | _ => b.id ++ "#" ++ Json.write inst

def insertE (q : List Entry) (e : Entry) : List Entry :=
  let later := (q.reverse.takeWhile fun p => decide (p.time > e.time)).length
  let pos := q.length - later
  q.take pos ++ [e] ++ q.drop pos

def initialMachine (b : BehaviorIn) : Machine :=
  { state := b.initial, vars := b.variables.foldl (fun vs v => objInsert vs v.name v.initial) [],
    types := b.types }

/-! ## Records -/

structure Draw where
  stream : String
  index : Nat
  value : UInt64
  deriving Inhabited

structure ResRecord where
  resource : String
  cls : String
  request : Option Nat
  action : String
  atTime : Nat
  waited : Option Nat
  served : Option Nat
  reason : Option String
  units : Option Nat
  deriving Inhabited

structure LinkRec where
  link : String
  queue : String
  message : Nat
  action : String
  atTime : Nat
  size : Nat
  deriving Inhabited

structure Fired2 where
  base : Fired
  inst : Value
  deriving Inhabited

structure Ignored2 where
  base : Ignored
  inst : Option Value
  deriving Inhabited

inductive Kind2 where
  | deliver | drop | delay | serviceDone | waitTimeout | clientTimeout | linkDone | faultEdge | wake
  deriving Inhabited, DecidableEq

def Kind2.name : Kind2 → String
  | .deliver => "deliver" | .drop => "drop" | .delay => "delay"
  | .serviceDone => "service-done" | .waitTimeout => "wait-timeout"
  | .clientTimeout => "client-timeout" | .linkDone => "link-done" | .faultEdge => "fault-edge"
  | .wake => "wake"

structure Step2 where
  index : Nat
  time : Nat
  kind : Kind2
  head : Entry
  fired : List Fired2
  ignored : List Ignored2
  faults : List FaultRecord
  responsible : List String
  resources : List ResRecord
  draws : List Draw
  config : Conf
  error : Option String
  links : List LinkRec := []
  deriving Inhabited

/-! ## Draws -/

/-- Draw the next value of a stream (the seed is present: inputs that draw without one are
refused). Returns the value, the draw record and the next counters. -/
def drawNext (seed : UInt64) (streams : List (String × Nat)) (name : String) :
    UInt64 × Draw × List (String × Nat) :=
  let i := lookup streams name
  let r := Random.draw seed name i
  (r, { stream := name, index := i, value := r }, bump streams name)

/-- Sample a distribution from a stream. `choice` without a seed takes its first value. -/
def sample (seed : Option UInt64) (streams : List (String × Nat)) (name : String) (d : Dist) :
    Nat × List Draw × List (String × Nat) :=
  match d, seed with
  | .fixed v, _ => (v, [], streams)
  | .choice vs, none => (vs.headD 0, [], streams)
  | .choice vs, some s =>
    let (r, dr, st) := drawNext s streams name
    (vs.getD (Random.index r vs.length) 0, [dr], st)
  | .uniform lo hi, some s =>
    let (r, dr, st) := drawNext s streams name
    (Random.uniformInt r lo hi, [dr], st)
  | .table pts, some s =>
    let (r, dr, st) := drawNext s streams name
    (Random.sampleTable r pts, [dr], st)
  | _, none => (0, [], streams)

/-! ## Expressions -/

def refsOf : Ast → List (List String)
  | .lit _ => []
  | .ref p => [p]
  | .un _ a => refsOf a
  | .bin _ a b => refsOf a ++ refsOf b

def numsOf (path : String) (vs : List Value) : Except String (List Rat) :=
  vs.mapM fun
    | .num x => .ok x
    | v => .error s!"Aggregate \"{path}\" needs numbers, got {v.typeName}."

/-- The first `clock-skew` fault (in `faults` order) on the machine `mk` acting at `t`. -/
def skewOf (env : Env) (mk : String) (t : Nat) : Option FaultIn :=
  env.faults.find? fun f => f.isKind "clock-skew" && f.actsAt t &&
    ((f.behavior.bind env.input.behavior?).any fun b => machineKey b f.inst == mk)

/-- The time machine `mk`'s clock reads at `t`: `⌊t · num / den⌋ + offset`, not below 0, under a clock skew. -/
def localTime (env : Env) (mk : String) (t : Nat) : Nat :=
  match skewOf env mk t with
  | some f => ((t * f.num / f.den : Nat) + f.offset).toNat
  | none => t

/-- The real duration of a timer of `d` on machine `mk`'s clock, set at `t`: `⌈d · den / num⌉` under a skew. -/
def timerDelay (env : Env) (mk : String) (t d : Nat) : Nat :=
  match skewOf env mk t with
  | some f => (d * f.den + f.num - 1) / f.num
  | none => d

/-- Resolve a reference in the scope of the instance with machine key `mk`. `view` gives the
instance's own variables as its earlier effects left them; `start`, the start-of-step
configuration, gives everything else: other machines' variables and states (`b.x`, `b.state`),
aggregates over instances and resources (snapshot reads, docs/simulation.md; WG-5681). In phase 1
the two are the same configuration. -/
def resolve (env : Env) (view start : Conf) (mk : String) (inst : Value) (payload : Value)
    (time : Nat) (path : List String) : Except String Value :=
  let i := env.input
  let joined := ".".intercalate path
  let machinesOf (b : BehaviorIn) : List Machine :=
    (start.instsOf b.id).filterMap fun v => start.machine? (machineKey b v)
  match path with
  | ["time"] => .ok (.num (↑(localTime env mk time) : Rat))
  | ["instance"] => .ok inst
  | [name] => .ok (((view.machine? mk).bind fun m => objGet? m.vars name).getD .undef)
  | ["event", f] => .ok (match payload with
    | .obj _ fs => (objGet? fs f).getD .undef
    | _ => .undef)
  | [r, "inUse"] =>
    match start.resource? r with
    | some s => .ok (.num (↑(Res.heldAll s.holds) : Rat))
    | none => .ok .undef
  | [r, "waiting"] =>
    match start.resource? r with
    | some s => .ok (.num (↑s.waiting.length : Rat))
    | none => .ok .undef
  | [r, "inUse", c] | [r, "waiting", c] =>
    match start.resource? r, i.resource? r with
    | some s, some d =>
      match d.classes.findIdx? (·.id == c) with
      | some k => .ok (.num (↑(if path[1]! == "inUse" then Res.heldC s.holds k
                             else Res.waitingC s.waiting k) : Rat))
      | none => .ok .undef
    | _, _ => .ok .undef
  | [b, name] =>
    match i.behavior? b with
    | none => .ok .undef
    | some bd =>
      let ks := start.instsOf b
      if ks.length > 1 then .error s!"Reference \"{joined}\" is ambiguous: \"{b}\" has {ks.length} instances."
      else match ks.head? >>= fun v => start.machine? (machineKey bd v) with
        | none => .ok .undef
        | some m => .ok (if name == "state" then .str m.state else (objGet? m.vars name).getD .undef)
  | [b, "instances", "count"] =>
    match i.behavior? b with
    | some bd => match bd.instances with
      | .single => .ok .undef
      | _ => .ok (.num (↑(start.instsOf b).length : Rat))
    | none => .ok .undef
  | [b, agg, x] =>
    match i.behavior? b with
    | none => .ok .undef
    | some bd =>
      match bd.instances with
      | .single => .ok .undef
      | _ =>
        let ms := machinesOf bd
        if agg == "count" then .ok (.num (↑(ms.filter (·.state == x)).length : Rat))
        else if agg == "sum" || agg == "min" || agg == "max" then do
          let ns ← numsOf joined (ms.map fun m => (objGet? m.vars x).getD .undef)
          match agg, ns with
          | "sum", _ => pure (.num (ns.foldl (· + ·) 0))
          | _, [] => pure .null
          | "min", n :: rest => pure (.num (rest.foldl (fun a b => if b < a then b else a) n))
          | _, n :: rest => pure (.num (rest.foldl (fun a b => if b > a then b else a) n))
        else .ok .undef
  | _ => .ok .undef

/-- Evaluate an expression: references are resolved first, in the order they appear, so a failed
resolution (an ambiguous reference, an aggregate over non-numbers) ends the step before any
evaluation error. -/
def evalIn (env : Env) (src : String) (view start : Conf) (mk : String) (inst payload : Value)
    (time : Nat) : Except String Value := do
  let ast ← compile src
  for p in refsOf ast do
    let _ ← resolve env view start mk inst payload time p
  eval (fun p => match resolve env view start mk inst payload time p with
    | .ok v => v
    | .error _ => .undef) (machineTys (view.machine? mk)) ast

def valueOf (env : Env) (x : Option Value) (view start : Conf) (mk : String) (inst payload : Value)
    (time : Nat) (nid : Nat) : Except String (Value × Nat) :=
  match x with
  | none => .error "Effect has no value."
  | some (.str src) => (evalIn env src view start mk inst payload time).map fun v => (v, nid)
  | some v => .ok (v.copy nid)

def guardHolds (env : Env) (t : TransitionIn) (view : Conf) (mk : String) (inst payload : Value)
    (time : Nat) : Except String Bool :=
  match t.guard with
  | none => .ok true
  | some g => match evalIn env g view view mk inst payload time with
    | .error e => .error e
    | .ok (.bool b) => .ok b
    | .ok _ => .error s!"Guard \"{g}\" of transition \"{t.id}\" did not evaluate to a boolean."

end Exegra.V2
