import Exegra.Elab

/-!
The calculus path's encoding context: the bookkeeping kept beside calculus entries (`PMeta`), what
the encoding needs from the input (`Info`), the conversions to format-2 entries and machines, the
queue with its bookkeeping, and the error messages of calculus errors in format 2's words.
-/

namespace Exegra.V2.B

open Exegra

abbrev Book := Core.Behav.Book

abbrev CEntry := Core.Behav.Entry

/-- The format-2 bookkeeping of a pending entry, kept beside the calculus entry. -/
structure PMeta where
  seq : Nat
  sched : Nat
  src : Src
  target : Option Addr := none
  sender : Option Addr := none
  timer : Option String := none
  copyOf : Option Nat := none
  /-- Format 2's kind of the entry (an event, or an entry of a resource). -/
  kind : EntryKind := .event
  /-- The routes decided for the entry: behaviour id and instance (format 2's `Entry.routes`). -/
  routes : Option (List (String × Value)) := none
  deriving Inhabited

/-- What the encoding needs from the input: the behaviours, the machine layout, and the names the
calculus numbers. -/
structure Info where
  input : Input
  env : Env
  behs : List BehaviorIn
  lay : List (Nat × Nat)
  fields : List String
  timers : List String
  /-- The routes in `Sys.routes` order, with their behaviours' indices. -/
  routes : List (Nat × RouteIn) := []
  /-- The key of each machine in the configuration at hand (a keyed instance's). -/
  keys : List (Option Core.Behav.Val) := []

/-- A calculus value as a format-2 value. -/
def toValue : Core.Behav.Val → Value
  | .int n => .num (n : Rat)
  | .rat q => .num q
  | .bool b => .bool b
  | .str s => .str s
  | .lit _ json => (Json.parse json).toOption.getD .null

def payloadKeys (v : Value) : List String :=
  match v with
  | .obj _ fs => fs.map (·.1)
  | _ => []

def mkInfo (i : Input) : Info :=
  let effs := i.behaviors.flatMap fun b => b.transitions.flatMap (·.effects)
  let fields := (i.scenario.steps.flatMap fun st => payloadKeys st.payload) ++
    (i.faults.flatMap fun f => payloadKeys f.payload) ++
    effs.flatMap (fun e => match e with
      | .emit _ _ pl _ | .timer _ _ _ pl | .request _ _ _ _ _ _ _ pl | .send _ _ pl _ _ _ => pl.map (·.1)
      | _ => []) ++ ["resource", "class", "waited", "served", "reason"]
  let timers := effs.flatMap fun e => match e with
    | .timer n .. | .cancel n => [n]
    | _ => []
  { input := i, env := envOf i, behs := i.behaviors, lay := Elab.layout i.behaviors, fields, timers,
    routes := Elab.routeList i }

namespace Info
variable (I : Info)

def beh (m : Nat) : BehaviorIn := I.behs.getD (I.lay.getD m (0, 0)).1 default
/-- The instance of machine `m`: its index, or for a slot of a keyed behaviour its key. -/
def inst (m : Nat) : Value :=
  if Elab.isKeyed (I.beh m) then ((I.keys.getD m none).map toValue).getD .null
  else .num (↑(I.lay.getD m (0, 0)).2 : Rat)
def key (m : Nat) : String := machineKey (I.beh m) (I.inst m)
def addr (m : Nat) : Addr := { behavior := (I.beh m).id, inst := I.inst m, incarnation := 0 }
def event (id : Nat) : String := I.input.events.getD id ""
def field (id : Nat) : String := (I.fields.find? (Elab.strId · == id)).getD ""
def timerName (id : Nat) : String := (I.timers.find? (Elab.strId · == id)).getD ""

/-- The information with the keys of machine states `ms`. -/
def withKeys (ms : List Core.Behav.MState) : Info := { I with keys := ms.map (·.key) }

end Info

def payloadValue (I : Info) (pl : List (Nat × Core.Behav.Val)) : Value :=
  .obj 0 (pl.map fun (f, v) => (I.field f, toValue v))

def toEntry (I : Info) (e : CEntry) (mt : PMeta) : Entry :=
  { seq := mt.seq, time := e.time, scheduledAt := mt.sched,
    event := (match mt.kind with | .event => I.event e.event | _ => ""),
    payload := (match mt.kind with | .event => payloadValue I e.payload | _ => .null),
    source := mt.src, kind := mt.kind, target := mt.target,
    sender := mt.sender, routes := mt.routes, timer := mt.timer, copyOf := mt.copyOf }

/-- A machine state as a format-2 machine. -/
def toMachine (I : Info) (m : Nat) (ms : Core.Behav.MState) : Machine :=
  let b := I.beh m
  { state := (Elab.statesOf b).getD ms.ctrl "",
    vars := (b.variables.zip ms.vars).foldl (fun vs (v, x) => objInsert vs v.name (toValue x)) [],
    types := b.types }

/-- The instances of each behaviour in machine states `ms`: a keyed behaviour's live slots, in
creation order (slot order), by key. -/
def insts (I : Info) (ms : List Core.Behav.MState) : List (String × List Value) :=
  let I := I.withKeys ms
  I.behs.zipIdx.map fun (b, j) =>
    (b.id, if Elab.isKeyed b then
        (((List.range (Elab.instCount b)).map (Elab.machineOf I.behs j)).filter
          (fun m => (ms[m]?.map (·.live)).getD false)).map I.inst
      else (List.range (Elab.instCount b)).map fun (k : Nat) => Value.num (k : Rat))

/-! ### The queue with its bookkeeping -/

/-- `insertByTime` on entries with their bookkeeping. -/
def insertP (q : List (CEntry × PMeta)) (x : CEntry × PMeta) : List (CEntry × PMeta) :=
  match q with
  | [] => [x]
  | y :: ys => if x.1.time < y.1.time then x :: y :: ys else y :: insertP ys x

/-- Format 2's id and sending time of each message on each link queue (WG-5683): the message in
transfer and those waiting, by (link, queue key). The calculus keeps the messages without them. -/
abbrev LQIds := List ((Nat × Option Nat) × (Option (Nat × Nat) × List (Nat × Nat)))

def LQIds.get (q : LQIds) (l : Nat) (k : Option Nat) : Option (Nat × Nat) × List (Nat × Nat) :=
  ((q.find? (·.1 == (l, k))).map (·.2)).getD (none, [])

def LQIds.set (q : LQIds) (l : Nat) (k : Option Nat) (x : Option (Nat × Nat) × List (Nat × Nat)) : LQIds :=
  if q.any (·.1 == (l, k)) then q.map fun p => if p.1 == (l, k) then ((l, k), x) else p
  else q ++ [((l, k), x)]

/-- A send's outcome on its queue, as settling decides it: propagated, started, queued, or a
failure (the transfer would end at or beyond `2^53`). -/
inductive LOut where
  | p | s | q | f
  deriving Inhabited, DecidableEq

/-- The outcomes of the sends of a delivery, in order, from its settling actions. -/
def planOf : List Core.Behav.Act → List LOut
  | [] => []
  | .prop .. :: as => .p :: planOf as
  | .put e :: as => (match e.kind with | .linkDone .. => [LOut.s] | _ => []) ++ planOf as
  | .note (.lqueued ..) :: as => .q :: planOf as
  | .fail _ :: _ => [.f]
  | _ :: as => planOf as

/-- A message sent in phase 2: its id (format 2's sequence number), the sequence number of the entry
its send created (propagated or started), and its drawn latency (propagated). -/
structure SMeta where
  mid : Nat
  eseq : Nat
  lat : Nat
  deriving Inhabited

/-! ### Messages -/

def errText : Core.Behav.Err → String
  | .divZero => "Division by zero"
  | .timeBound => "Value time exceeds 2^53."
  | .inexact => "Division with a remainder: an untyped / must be exact"
  | .overflow => "Integer overflow: an untyped result is outside -9007199254740991..9007199254740991"
  | .operand => "An untyped operand is outside -9007199254740991..9007199254740991"
  | .absentField _ => "Unknown reference"
  | .unknownRef => "Unknown reference"
  | .fieldSort _ => "Payload field of another sort"
  | .sort => "Sort error"
  | .shape => "Shape error"
  | .noRequester => "Effect has no requester."
  | .release _ _ _ _ _ => "A release of more units than held."
  | .serviceBound _ => "Value service time exceeds 2^53."
  | .scaleBound _ => "Value demand scale exceeds 2^32."
  | .routeField _ => "Route needs a payload field."
  | .routeFull _ => "Behavior would exceed its instances."
  | .ambiguous => "Ambiguous reference"
  | .keySort => "Instance key of another sort"
  | .size _ _ => "Size of emit must be an integer in [0, 2^40)."
  | .delay _ _ => "Delay of timer must be a whole number of at least 0."
  | .delayBound _ => "Delay of timer is 2^53 base units or more."
  | .units _ _ => "Effect units are not a whole number in [1, 2^32)."

/-- The message of a failed route decision (format 2's `decideRoutes`): `ev` is the entry's
event. -/
def routeErrText (I : Info) (ev : String) : Core.Behav.Err → String
  | .routeField i =>
    let (j, r) := I.routes.getD i (0, default)
    s!"Route of \"{ev}\" to \"{(I.behs.getD j default).id}\" needs payload field \"{r.field.getD ""}\"."
  | .routeFull i =>
    let b := I.behs.getD (I.routes.getD i (0, default)).1 default
    s!"Behavior \"{b.id}\" would exceed {Elab.instCount b} instances."
  | err => errText err

end Exegra.V2.B
