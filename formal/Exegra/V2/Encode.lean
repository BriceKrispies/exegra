import Exegra.V2.Metrics

/-!
The format-2 trace as JSON (`V2.Encode.trace`), shared by both paths, and `runInputLegacy`, the
legacy interpreter on a decoded input.
-/

namespace Exegra.V2

open Exegra.Res (ResourceDecl ClassDecl Req Hold RState)

/-! ## Trace encoding -/

namespace Encode

open Exegra.Encode (o s nat a strings)

def n (k : Nat) : Value := .num (↑k : Rat)

def addr (x : Addr) : Value :=
  o [("behavior", s x.behavior), ("instance", x.inst), ("incarnation", n x.incarnation)]

def source : Src → Value
  | .scenario step => o [("kind", s "scenario"), ("step", nat step)]
  | .fault f => o [("kind", s "fault"), ("fault", s f)]
  | .transition t b => o [("kind", s "transition"), ("transition", s t), ("behavior", s b)]
  | .resource r q out => o [("kind", s "resource"), ("resource", s r), ("request", n q), ("outcome", s out)]
  | .arrival w k cl => o [("kind", s "arrival"), ("workload", s w), ("n", n k),
                          ("client", match cl with | some c => s c | none => .null)]
  | .clientTimeout w k cl => o [("kind", s "client-timeout"), ("workload", s w), ("n", n k), ("client", s cl)]
  | .timer b v t => o [("kind", s "timer"), ("behavior", s b), ("instance", v), ("timer", s t)]
  | .link l m => o [("kind", s "link"), ("link", s l), ("message", n m)]

def opt (k : String) : Option Value → List (String × Value)
  | some v => [(k, v)]
  | none => []

def entryFields (e : Entry) : List (String × Value) :=
  (match e.kind with
   | .event => []
   | .serviceDone r q _ _ => [("kind", s "service-done"), ("resource", s r), ("request", n q.id)]
   | .waitTimeout r q => [("kind", s "wait-timeout"), ("resource", s r), ("request", n q)]
   | .wake r q => [("kind", s "wake"), ("resource", s r), ("request", n q)]
   | .clientTimeout w k q => [("kind", s "client-timeout"), ("workload", s w), ("client", n k), ("request", n q)]
   | .linkDone l k m => [("kind", s "link-done"), ("link", s l), ("queue", s k), ("message", n m)]
   | .faultEdge f on => [("kind", s "fault-edge"), ("fault", s f), ("edge", s (if on then "at" else "until"))]
   | .crash f => [("kind", s "fault-edge"), ("fault", s f), ("edge", s "crash")]
   | .restart f b v k => [("kind", s "fault-edge"), ("fault", s f), ("edge", s "restart"), ("behavior", s b), ("instance", v), ("incarnation", n k)]) ++
  opt "target" (e.target.map addr) ++ opt "from" (e.sender.map addr) ++
  (match e.routes with
   | some (r :: rs) => [("routes", o ((r :: rs).map fun (b, v) => (b, v)))]
   | _ => []) ++
  (if e.first.isSome then [("first", .bool true)] else []) ++
  opt "timer" (e.timer.map s) ++ opt "copyOf" (e.copyOf.map n)

def pending (e : Entry) : Value :=
  o ([("seq", n e.seq), ("time", n e.time), ("scheduledAt", n e.scheduledAt),
      ("event", if e.event == "" then .null else s e.event), ("payload", e.payload),
      ("source", source e.source)] ++ entryFields e)

def resource (c : Conf) (d : ResourceDecl) : Value :=
  match c.resource? d.id with
  | none => .null
  | some st =>
    o [("capacity", n st.capacity),
       ("held", a (st.holds.map fun h =>
          o ([("instance", s h.owner), ("class", s (classId d h.cls)), ("units", n h.units)] ++
             opt "request" (h.req.map n)))),
       ("waiting", a (st.waiting.map fun r =>
          o [("request", n r.id), ("requester", s r.owner), ("class", s (classId d r.cls)),
             ("units", n r.units), ("since", n r.since), ("seq", n r.id)]))]

def msg (m : Msg) : Value :=
  o ([("message", n m.id), ("event", s m.event), ("size", n m.size), ("sentAt", n m.sentAt),
      ("payload", m.payload)] ++ opt "target" (m.target.map addr) ++ opt "from" (m.sender.map addr))

def lqueue (q : LQueue) : Value :=
  o [("inTransfer", match q.inTransfer with | some m => msg m | none => .null),
     ("waiting", a (q.waiting.map msg)),
     ("lastDelivery", match q.lastDelivery with | some t => n t | none => .null)]

def linkRec (r : LinkRec) : Value :=
  o [("link", s r.link), ("queue", s r.queue), ("message", n r.message), ("action", s r.action),
     ("at", n r.atTime), ("size", n r.size)]

def configuration (i : Input) (c : Conf) : Value :=
  o [("time", n c.time),
     ("machines", o (c.machines.map fun (id, m) =>
        (id, o [("state", s m.state), ("vars", .obj 0 m.vars)]))),
     ("pending", a (c.pending.map pending)),
     ("resources", o (i.resources.map fun d => (d.id, resource c d))),
     ("links", o (i.links.map fun l =>
        (l.id, o ((c.lqueues.filter (·.1.1 == l.id)).map fun ((_, k), q) => (k, lqueue q))))),
     ("timers", o (c.pending.filterMap fun e => e.timer.map fun t => (t, n e.seq))),
     ("workloads", o (c.workloads.map fun (id, w) =>
        (id, o ([("instants", n w.instants), ("arrivals", n w.arrivals), ("repetition", n w.cursor.rep),
                ("phase", n w.cursor.phase), ("j", n w.cursor.j),
                ("last", match w.cursor.last with | some t => n t | none => .null),
                ("done", .bool w.cursor.done)] ++
                (match (i.workloads.find? (·.id == id)).map (·.kind) with
                 | some .closed => [("clients", a (w.clients.map fun x => match x with
                     | some k => n k
                     | none => .null))]
                 | _ => []) ++
                (if w.groups.isEmpty then [] else [("groups", a (w.groups.map n))]))))),
     ("meters", o []),
     ("routeCounters", o (c.routeCounters.map fun (k, v) => (k, n v))),
     ("streams", o (c.streams.map fun (k, v) => (k, n v))),
     ("down", strings c.down),
     ("activeFaults", strings c.active),
     ("incarnations", o (c.machines.map fun (k, _) => (k, n (c.incOf k))))]

def draw (d : Draw) : Value :=
  o [("stream", s d.stream), ("index", n d.index), ("value", s (toString d.value.toNat))]

def resRecord (r : ResRecord) : Value :=
  o ([("resource", s r.resource), ("class", s r.cls),
      ("request", match r.request with | some q => n q | none => .null),
      ("action", s r.action), ("at", n r.atTime)] ++
     opt "waited" (r.waited.map n) ++ opt "served" (r.served.map n) ++
     opt "reason" (r.reason.map s) ++ opt "units" (r.units.map n))

def fired (f : Fired2) : Value :=
  match Exegra.Encode.fired f.base with
  | .obj k fs => .obj k (fs ++ [("instance", f.inst)])
  | v => v

def step (i : Input) (st : Step2) : Value :=
  let e := st.head
  o ([("index", n st.index), ("time", n st.time), ("kind", s st.kind.name),
      ("event", o ([("id", if e.event == "" then .null else s e.event), ("payload", e.payload),
                    ("seq", n e.seq), ("source", source e.source), ("scheduledAt", n e.scheduledAt)] ++
                   entryFields e)),
      ("fired", a (st.fired.map fired)),
      ("ignored", a (st.ignored.map fun ig =>
         o ([("behavior", s ig.base.behavior),
             ("reason", s (if ig.inst.isNone then "no-instance" else ig.base.reason.name)),
             ("considered", strings ig.base.considered)] ++ opt "instance" ig.inst))),
      ("faults", a (st.faults.map fun f => o [("fault", s f.fault), ("effect", s f.effect.name)])),
      ("responsible", strings st.responsible),
      ("resources", a (st.resources.map resRecord)),
      ("links", a (st.links.map linkRec)),
      ("draws", a (st.draws.map draw)),
      ("config", configuration i st.config)] ++
     match st.error with
     | some m => [("error", o [("message", s m)])]
     | none => [])

def quantileValue : Option (Option Nat) → Value
  | none => o [("value", .null), ("empty", .bool true)]
  | some none => o [("value", .null), ("infinite", .bool true)]
  | some (some v) => o [("value", n v)]

def samplesValue (samples : List (Option Nat)) (qs : List (String × Nat × Nat)) : Value :=
  let fin := samples.filterMap id
  o [("count", n samples.length), ("finite", n fin.length), ("infinite", n (samples.length - fin.length)),
     ("sum", n (fin.foldl (· + ·) 0)), ("max", match fin.max? with | some m => n m | none => .null),
     ("quantiles", o (qs.map fun (key, a, b) => (key, quantileValue (nearestRank samples a b))))]

/-- A class's requests measured in `[lo, hi)` (attributed by start time). -/
def classValue (qs : List (String × Nat × Nat)) (acc : ClassAcc) (lo hi : Nat) : Value :=
  let ms := acc.reqs.filter fun r => decide (lo ≤ r.start) && decide (r.start < hi)
  let cnt (rs : List Rq) (x : String) := (rs.filter fun r => (r.outcome.map (·.1)) == some x).length
  let leg := ms.filter (·.legit == some true)
  o [("measured", n ms.length),
     ("outcomes", o [("ok", n (cnt ms "ok")), ("refused", n (cnt ms "refused")), ("timeout", n (cnt ms "timeout")),
                     ("error", n (cnt ms "error")), ("censored", n (ms.filter (·.outcome.isNone)).length)]),
     ("responseTime", samplesValue (ms.map (·.sample)) qs),
     ("legitimate", o [("measured", n leg.length), ("refused", n (cnt leg "refused"))])]

/-- What the measured outputs read of a step's firings: its time and the `(behavior, transition)` of
each firing. -/
def firings (st : Step2) : Nat × List (String × String) :=
  (st.time, st.fired.map fun f => (f.base.behavior, f.base.transition))

/-- Firings of each transition (`<behavior>.<transition>`) in `[lo, hi)`, from the firings of the steps. -/
def transitionsOf (i : Input) (fs : List (Nat × List (String × String))) (lo hi : Nat) : Value :=
  let fired := (fs.filter fun p => decide (lo ≤ p.1) && decide (p.1 < hi)).flatMap (·.2)
  o (i.behaviors.flatMap fun b => b.transitions.map fun tr =>
    (s!"{b.id}.{tr.id}", n (fired.filter fun f => f.1 == b.id && f.2 == tr.id).length))

/-- Firings of each transition (`<behavior>.<transition>`) in `[lo, hi)`. -/
def transitionsValue (i : Input) (steps : List Step2) (lo hi : Nat) : Value :=
  transitionsOf i (steps.map firings) lo hi

/-! ### Firing counters

What `transitionsOf` reads of a window, counted as the run goes: one count per transition, so a run
whose output is metrics only keeps a counter per window instead of every step's firings
(`Exegra.V2.Stream`). -/

/-- The firings of the transition `k` in a step's firings. -/
def countOf (k : String × String) (fired : List (String × String)) : Nat :=
  (fired.filter fun f => f.1 == k.1 && f.2 == k.2).length

/-- One count per transition, `(behavior, transition)`, in the input's order. -/
abbrev Counter := List ((String × String) × Nat)

def Counter.init (i : Input) : Counter :=
  i.behaviors.flatMap fun b => b.transitions.map fun tr => ((b.id, tr.id), 0)

/-- Count a step's firings when its time is in `[lo, hi)`. -/
def Counter.push (lo hi : Nat) (c : Counter) (p : Nat × List (String × String)) : Counter :=
  if decide (lo ≤ p.1) && decide (p.1 < hi) then c.map fun e => (e.1, e.2 + countOf e.1 p.2) else c

def Counter.value (c : Counter) : Value := o (c.map fun e => (s!"{e.1.1}.{e.1.2}", n e.2))

theorem Counter.push_fold (lo hi : Nat) :
    ∀ (fs : List (Nat × List (String × String))) (c : Counter),
      fs.foldl (Counter.push lo hi) c =
        c.map fun e => (e.1, e.2 + countOf e.1 ((fs.filter fun p => decide (lo ≤ p.1) && decide (p.1 < hi)).flatMap (·.2)))
  | [], c => by simp [countOf]
  | p :: fs, c => by
    rw [List.foldl_cons, Counter.push_fold lo hi fs]
    by_cases hp : (decide (lo ≤ p.1) && decide (p.1 < hi)) = true
    · simp only [Counter.push, hp, ↓reduceIte, List.map_map, Function.comp_def, List.filter_cons,
        List.flatMap_cons, countOf, List.filter_append, List.length_append, Nat.add_assoc]
    · simp only [Counter.push, hp, Bool.false_eq_true, ↓reduceIte, List.filter_cons]

/-- **Counting as the run goes gives the firings of each transition in the window.** -/
theorem transitionsOf_fold (i : Input) (fs : List (Nat × List (String × String))) (lo hi : Nat) :
    (fs.foldl (Counter.push lo hi) (Counter.init i)).value = transitionsOf i fs lo hi := by
  rw [Counter.push_fold]
  simp [Counter.value, Counter.init, transitionsOf, countOf, List.map_flatMap, Function.comp_def]

/-- The series' buckets `[lo, hi)` over the main window, none without a series. -/
def buckets (i : Input) : List (Nat × Nat) :=
  let w := i.scenario.warmup.getD 0
  let h := i.scenario.horizon.getD 0
  match i.series with
  | some b => (List.range ((h - w) / b)).map fun k => (w + k * b, w + k * b + b)
  | none => []

/-- The requests, transitions and resources measured in `[w, h)`, from what the measured outputs read
of the run: each request class's lifecycle, the transitions fired in the window (`tv`), the steps'
resource records, and each resource's signals integrated over the window. -/
def windowMetricsWith (i : Input) (accs : List (ReqClassIn × ClassAcc)) (tv : Value)
    (recs : List ResRecord) (sgs : List (ResourceDecl × ResSignals)) (w h : Nat) : List (String × Value) :=
  let qs := i.metrics.getD [("0.5", 1, 2), ("0.9", 9, 10), ("0.99", 99, 100)]
  [("requests", o (accs.map fun (c, acc) =>
     (c.id, match classValue qs acc w h with
       | .obj k fs => .obj k (fs ++ [("unkeyed", n acc.unkeyed), ("duplicate", n acc.duplicate),
                                     ("lateEnds", n acc.lateEnds), ("window", n (h - w))])
       | v => v))),
   ("transitions", tv),
   ("resources", o (sgs.map fun (d, sg) =>
     let ws := waitSamples d.id w h recs
     let fin := ws.filterMap id
     (d.id, o [
       ("utilisation", o [("busy", n sg.busy), ("capacityTime", n sg.capTime), ("max", n sg.maxHeld)]),
       ("queueLength", o [("integral", n sg.queueInt), ("window", n (h - w)), ("max", n sg.maxWaiting)]),
       ("waitingTime", o [("count", n ws.length), ("finite", n fin.length),
                          ("infinite", n (ws.length - fin.length)), ("sum", n (fin.foldl (· + ·) 0)),
                          ("max", match fin.max? with | some m => n m | none => .null),
                          ("quantiles", o (qs.map fun (key, a, b) => (key, quantileValue (nearestRank ws a b))))])])))]

/-- The measured outputs from what they read of the run (`windowMetricsWith`): the transitions fired
in the main window (`tv`) and in each bucket of the series (`series`, in `buckets` order), the signals
of each resource over the main window (`sgs`), and each extra window's signals and transitions
(`wins`, in `metrics.windows` order). -/
def metricsWith (i : Input) (accs : List (ReqClassIn × ClassAcc)) (tv : Value) (series : List ((Nat × Nat) × Value))
    (recs : List ResRecord) (sgs : List (ResourceDecl × ResSignals))
    (wins : List ((Nat × Nat) × List (ResourceDecl × ResSignals) × Value)) : Value :=
  let w := i.scenario.warmup.getD 0
  let h := i.scenario.horizon.getD 0
  let qs := i.metrics.getD [("0.5", 1, 2), ("0.9", 9, 10), ("0.99", 99, 100)]
  o ([("window", o [("from", n w), ("until", n h)])] ++ windowMetricsWith i accs tv recs sgs w h ++
     (match i.series with
     | some b =>
       [("series", o [("bucket", n b), ("buckets", a (series.map fun ((lo, hi), btv) =>
          o [("from", n lo), ("until", n hi),
             ("requests", o (accs.map fun (c, acc) => (c.id, classValue qs acc lo hi))),
             ("transitions", btv)]))])]
     | none => []) ++
     (if i.windows.isEmpty then [] else
       [("windows", a (wins.map fun ((lo, hi), sgs, wtv) =>
          o ([("from", n lo), ("until", n hi)] ++ windowMetricsWith i accs wtv recs sgs lo hi)))]))

/-- Each resource's signals integrated over `[w, h)` from the run's configurations. -/
def signalsOver (t : Trace2) (w h : Nat) : List (ResourceDecl × ResSignals) :=
  t.input.resources.map fun d => (d, integrate d w h (signalPoints t.initial t.steps) {})

/-- **The measured outputs of a run**, a function of its trace (`docs/simulation.md`, "Measured
outputs"). A run whose output is metrics only computes them without keeping the trace
(`Exegra.V2.Stream`, equal by `Stream.metrics_fold`). -/
def metrics (t : Trace2) : Value :=
  let i := t.input
  let fs := t.steps.map firings
  let w := i.scenario.warmup.getD 0
  let h := i.scenario.horizon.getD 0
  metricsWith i (i.requests.map fun c => (c, lifecycle i c t.steps)) (transitionsOf i fs w h)
    ((buckets i).map fun (lo, hi) => ((lo, hi), transitionsOf i fs lo hi))
    (t.steps.flatMap (·.resources)) (signalsOver t w h)
    (i.windows.map fun (lo, hi) => ((lo, hi), signalsOver t lo hi, transitionsOf i fs lo hi))

/-- A trace from its parts: `body` is the initial configuration and the steps, or nothing when the
output is metrics only; `measured` gives the measured outputs, asked only when the input measures. -/
def traceParts (i : Input) (initialDraws : List Draw) (faults : List String) (body : List (String × Value))
    (taken : Nat) (outcome : Outcome2) (final : Conf) (measured : Unit → Value) : Value :=
  let truncated := outcome == .stepLimit || outcome == .error
  o ([("version", n 2), ("timeUnit", s i.unit),
      ("seed", match i.scenario.seed with | some x => s (toString x.toNat) | none => .null),
      ("scenarioId", s i.scenario.id), ("faults", strings faults),
      ("initialDraws", a (initialDraws.map draw))] ++ body ++
     [("stepsTaken", n taken), ("outcome", s outcome.name),
      ("truncated", .bool truncated), ("final", configuration i final)] ++
     (if i.measures then [("metrics", measured ())] else []))

def trace (t : Trace2) : Value :=
  let i := t.input
  traceParts i t.initialDraws t.faults
    (if i.scenario.output == "metrics" then [] else
      [("initial", configuration i t.initial), ("steps", a (t.steps.map (step i)))])
    t.steps.length t.outcome t.final (fun _ => metrics t)

end Encode

/-- The legacy interpreter on a decoded version-2 input: a refusal, or the trace JSON text. It
runs every input outside the behaviour calculus (`Exegra.V2.runInput`, Format2B.lean, dispatches),
and `exegra-lean --legacy` runs it on every input for the differential check. -/
def runInputLegacy (i : Input) : Except String String := do
  validate i
  pure (Json.write (Encode.trace (traceOf i)))

end Exegra.V2
