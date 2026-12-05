import Exegra.V2.Refuse

/-!
Measured outputs and the request lifecycle, a pure function of a trace: both paths' traces are
measured here when they are encoded (`V2/Encode.lean`).
-/

namespace Exegra.V2

open Exegra.Res (ResourceDecl ClassDecl Req Hold RState)

/-! ## Measured outputs

Metrics are a pure function of the run (`docs/simulation.md`, "Measured outputs"), here of the
trace: the window is `W = [warmup, horizon)`; signals are piecewise constant between steps, the
initial configuration's value holding from 0 and the last value holding to the horizon; waiting
times are attributed by the request's `since`, one sample per enqueued request, `waited` for a
grant and +∞ (`none`) for a request removed without one or still waiting when the run ends. -/

structure ResSignals where
  busy : Nat := 0
  capTime : Nat := 0
  maxHeld : Nat := 0
  queueInt : Nat := 0
  maxWaiting : Nat := 0
  deriving Inhabited

/-- Units held, requests waiting and capacity of a resource in a configuration. -/
def signalsAt (d : ResourceDecl) (c : Conf) : Nat × Nat × Nat :=
  match c.resource? d.id with
  | some s => (Res.sumUnits (fun _ => true) s.holds, s.waiting.length, s.capacity)
  | none => (0, 0, 0)

/-- Add the segment `[a, b)` with the signals `(held, waiting, capacity)`, clipped to `[w, h)`. -/
def addSeg (w h a b : Nat) (sg : Nat × Nat × Nat) (acc : ResSignals) : ResSignals :=
  let len := min b h - max a w
  if len = 0 then acc else
  let (held, waiting, cap) := sg
  { busy := acc.busy + held * len, capTime := acc.capTime + cap * len, maxHeld := max acc.maxHeld held,
    queueInt := acc.queueInt + waiting * len, maxWaiting := max acc.maxWaiting waiting }

/-- Add the segment `[a, b)` with the configuration's values, clipped to `[w, h)`. -/
def addSegment (d : ResourceDecl) (w h a b : Nat) (c : Conf) (acc : ResSignals) : ResSignals :=
  addSeg w h a b (signalsAt d c) acc

/-- Integrate a resource's signals over `[w, h)` from the points `(time, configuration)`. -/
def integrate (d : ResourceDecl) (w h : Nat) : List (Nat × Conf) → ResSignals → ResSignals
  | [], acc => acc
  | [(t, c)], acc => addSegment d w h t (max t h) c acc
  | (t, c) :: (t', c') :: rest, acc => integrate d w h ((t', c') :: rest) (addSegment d w h t t' c acc)

/-- The waiting-time samples of a resource for requests enqueued in `[w, h)`, in enqueue order. -/
def waitSamples (r : String) (w h : Nat) (recs : List ResRecord) : List (Option Nat) :=
  let mine := recs.filter (·.resource == r)
  (mine.filter fun x => x.action == "enqueued" && decide (w ≤ x.atTime) && decide (x.atTime < h)).map fun x =>
    match mine.find? fun y => y.request == x.request &&
        ["granted", "refused", "shed", "dropped", "timed-out"].contains y.action with
    | some y => if y.action == "granted" then some (y.waited.getD 0) else none
    | none => none

/-- Nearest rank `max(1, ⌈a·n/b⌉)` over samples sorted ascending with +∞ last. -/
def nearestRank (samples : List (Option Nat)) (a b : Nat) : Option (Option Nat) :=
  let n := samples.length
  if n = 0 then none else
  let finite := (samples.filterMap id).mergeSort (· ≤ ·)
  let rank := max 1 ((a * n + b - 1) / b)
  some (finite[rank - 1]?)

def signalPoints (initial : Conf) (steps : List Step2) : List (Nat × Conf) :=
  (0, initial) :: steps.map fun st => (st.time, st.config)

/-! ## The request lifecycle

Requests of a class start when an original entry of its start event (from its workload, if one is
named) is first taken as head, whatever the step then does; their key is the entry's
`payload[key]` (as canonical JSON) and their start time its `scheduledAt`. A start entry that is
dropped, or delivered while no transition fires on it, ends its request at once with outcome
`error`; a delayed copy (`copyOf`) carries the decision to the step that takes it. A request ends
at the first delivery (a `deliver` step that does not fail) of an end event of its class carrying
its key, with that end's outcome, or with `timeout` at its closed client's `client-timeout` step.
A request not ended when the run ends is censored. -/

structure Rq where
  key : String
  start : Nat
  origSeq : Nat
  legit : Option Bool
  outcome : Option (String × Nat) := none
  deriving Inhabited

structure ClassAcc where
  reqs : List Rq := []
  unkeyed : Nat := 0
  duplicate : Nat := 0
  lateEnds : Nat := 0
  deriving Inhabited

def payloadKey (p : Value) (k : String) : Option String :=
  match p with
  | .obj _ fs => match objGet? fs k with
    | some .undef | none => none
    | some v => some (Json.write v)
  | _ => none

/-- Whether an entry belongs to a class's start: its event, and its workload when one is named. -/
def startsClass (c : ReqClassIn) (h : Entry) : Bool :=
  h.event == c.startEvent && (match h.kind with | .event => true | _ => false) &&
  (match c.startWorkload with
   | none => true
   | some w => match h.source with
     | .arrival w' _ _ => w' == w
     | _ => false)

/-- The legitimacy of a request, from the workload that started it: an arrival's workload, or the
population whose client instance emitted the start entry. -/
def legitOf (i : Input) (h : Entry) : Option Bool :=
  match h.source with
  | .arrival w _ _ => (i.workloads.find? (·.id == w)).map (·.legitimate)
  | .transition _ b =>
    match h.sender with
    | some { inst := .str s, .. } =>
      (i.workloads.find? fun w => w.kind == .population && w.behavior == b && s.startsWith (w.id ++ ":")).map
        (·.legitimate)
    | _ => none
  | _ => none

def endWhere (p : Rq → Bool) (o : String) (t : Nat) : List Rq → List Rq
  | [] => []
  | r :: rs => if r.outcome.isNone && p r then { r with outcome := some (o, t) } :: rs else r :: endWhere p o t rs

/-- One end per request: ending requests never changes a request that has already ended. -/
theorem endWhere_keeps_ended (p : Rq → Bool) (o : String) (t : Nat) :
    ∀ (rs : List Rq) (i : Nat) (r : Rq), rs[i]? = some r → r.outcome.isSome = true →
      (endWhere p o t rs)[i]? = some r := by
  intro rs
  induction rs with
  | nil => intro i r h; simp at h
  | cons x xs ih =>
    intro i r h hs
    unfold endWhere
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have : (x.outcome.isNone && p x) = false := by
        cases ho : x.outcome <;> simp_all
      simp [this]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      split <;> simp [ih k r h hs, h]

/-- Ending requests changes at most the outcome: every request keeps its key and start. -/
theorem endWhere_length (p : Rq → Bool) (o : String) (t : Nat) :
    ∀ rs : List Rq, (endWhere p o t rs).length = rs.length := by
  intro rs
  induction rs with
  | nil => rfl
  | cons x xs ih => unfold endWhere; split <;> simp [ih]

def lifeStep (i : Input) (c : ReqClassIn) (acc : ClassAcc) (st : Step2) : ClassAcc :=
  let h := st.head
  let failed := st.error.isSome
  let isStart := startsClass c h
  -- the start, on the original entry
  let acc := if isStart && h.copyOf.isNone then
      match payloadKey h.payload c.key with
      | none => { acc with unkeyed := acc.unkeyed + 1 }
      | some k =>
        if acc.reqs.any (fun r => r.key == k && r.outcome.isNone) then { acc with duplicate := acc.duplicate + 1 }
        else { acc with reqs := acc.reqs ++ [{ key := k, start := h.scheduledAt, origSeq := h.seq, legit := legitOf i h }] }
    else acc
  -- a start entry that is lost ends its request with `error`
  let acc := if isStart && !failed &&
      (st.kind == .drop || (st.kind == .deliver && st.fired.isEmpty)) then
      let orig := h.copyOf.getD h.seq
      { acc with reqs := endWhere (·.origSeq == orig) "error" st.time acc.reqs }
    else acc
  -- ends: deliveries of an end event carrying the key
  let acc := if st.kind == .deliver && !failed then
      match c.ends.find? (·.1 == h.event), payloadKey h.payload c.key with
      | some (_, o), some k =>
        if acc.reqs.any (fun r => r.key == k && r.outcome.isNone) then
          { acc with reqs := endWhere (·.key == k) o st.time acc.reqs }
        else if acc.reqs.any (·.key == k) then { acc with lateEnds := acc.lateEnds + 1 }
        else acc
      | _, _ => acc
    else acc
  -- a closed client's timeout
  match h.kind with
  | .clientTimeout w _ n =>
    match i.workloads.find? (·.id == w) with
    | some wl =>
      if wl.event == c.startEvent && (c.startWorkload.all (· == w)) then
        let k := Json.write (.str s!"{w}#{n}")
        { acc with reqs := endWhere (·.key == k) "timeout" st.time acc.reqs }
      else acc
    | none => acc
  | _ => acc

def lifecycle (i : Input) (c : ReqClassIn) (steps : List Step2) : ClassAcc :=
  steps.foldl (lifeStep i c) {}

/-- The sample of a request: its response time when it ended `ok`, else +∞ (`none`). -/
def Rq.sample (r : Rq) : Option Nat :=
  match r.outcome with
  | some ("ok", t) => some (t - r.start)
  | _ => none

end Exegra.V2
