import Exegra.V2.Effects

/-!
The legacy interpreter's step and run: routes (`decideRoutes`), arrivals (`arrive`, `replies`), the
step, and the run to a trace (`traceOf`). The calculus path reuses `replies` (`V2/B/Step.lean`) and
`arrive` (`V2/B/Run.lean`), and words its route errors as `decideRoutes` does; the legacy path
still runs workloads, wakes, keyed instances, faults with routes or resources, clock skew and
drawn restart delays. A feature of the step lands here and, if the calculus covers it, in
`V2/B/Step.lean`.
-/

namespace Exegra.V2

open Exegra.Res (ResourceDecl ClassDecl Req Hold RState)

/-! ## Routes -/

/-- Decide the routed instances of an entry first taken as head, creating keyed instances. -/
def decideRoutes (env : Env) (c : Conf) (head : Entry) :
    Except String (List (String × Value) × Conf × List Draw) :=
  env.behaviors.foldlM (fun (acc, c, drs) b =>
    match env.input.route? head.event b.id with
    | none => .ok (acc, c, drs)
    | some r =>
      let all := c.instsOf b.id
      -- every route but `key` chooses among the instances that are up
      let insts := all.filter fun v => !c.isDown (machineKey b v)
      let ckey := s!"{r.event}:{r.behavior}"
      let stream := s!"route:{r.event}:{r.behavior}"
      match r.rby with
      | "key" =>
        let f := r.field.getD ""
        let v := match head.payload with
          | .obj _ fs => (objGet? fs f).getD .undef
          | _ => .undef
        if v matches .undef then
          .error s!"Route of \"{head.event}\" to \"{b.id}\" needs payload field \"{f}\"."
        else match b.instances with
          | .keyed _ max =>
            let key := (v.copy 0).1
            if all.any (fun k => Json.write k == Json.write v) then
              .ok (acc ++ [(b.id, (all.find? (fun k => Json.write k == Json.write v)).getD key)], c, drs)
            else if all.length ≥ max then
              .error s!"Behavior \"{b.id}\" would exceed {max} instances."
            else
              let c := { c with insts := c.insts.map fun (k, xs) => if k == b.id then (k, xs ++ [key]) else (k, xs) }
              let c := c.setMachine (machineKey b key) (initialMachine b)
              .ok (acc ++ [(b.id, key)], c, drs)
          | _ =>
            if insts.isEmpty then .ok (acc, c, drs) else
            let h := Random.fnv1a64 (Json.write v)
            .ok (acc ++ [(b.id, insts.getD (h.toNat % insts.length) .null)], c, drs)
      | "round-robin" =>
        if insts.isEmpty then .ok (acc, c, drs) else
        let n := lookup c.routeCounters ckey
        .ok (acc ++ [(b.id, insts.getD (n % insts.length) .null)],
             { c with routeCounters := bump c.routeCounters ckey }, drs)
      | "least-busy" =>
        if insts.isEmpty then .ok (acc, c, drs) else
        let load (v : Value) : Nat :=
          match r.resource.bind c.resource? with
          | some s =>
            let mk := machineKey b v
            Res.sumUnits (fun h => h.owner == mk) s.holds + (s.waiting.filter (·.owner == mk)).length
          | none => 0
        let best := insts.foldl (fun acc v => match acc with
          | none => some v
          | some u => if load v < load u then some v else some u) none
        .ok (acc ++ [(b.id, best.getD .null)], c, drs)
      | _ =>
        -- random, any: a draw from the route's stream; `any` without a seed takes instance 0
        if insts.isEmpty then .ok (acc, c, drs) else
        match env.input.scenario.seed with
        | none => .ok (acc ++ [(b.id, insts.getD 0 .null)], c, drs)
        | some seed =>
          let (x, dr, streams) := drawNext seed c.streams stream
          .ok (acc ++ [(b.id, insts.getD (Random.index x insts.length) .null)], { c with streams }, drs ++ [dr]))
    ([], c, [])

structure Config where
  conf : Conf
  seq : Nat
  nid : Nat
  attempts : List (String × Nat)
  delayedBy : List (Nat × List String)
  taken : Nat

/-! ## Arrivals -/

/-- The address index of user `k`: users fill address 0, then 1, and so on. -/
def groupOf : List Nat → Nat → Nat → Nat
  | [], _, a => a
  | g :: gs, k, a => if k < g then a else groupOf gs (k - g) (a + 1)

/-- The address of client `k` of a workload: `<w>@<a>` with address groups, else the client. -/
def addressOf (w : WorkloadIn) (st : WState) (k : Nat) : String :=
  match w.groupSize with
  | some _ => s!"{w.id}@{groupOf st.groups k 0}"
  | none => s!"{w.id}:{k}"

/-- The generated payload of entry `n` of a workload for `client`: the payload fields in
declaration order (`payload:<w>:<field>`), then the request id, client and address. -/
def genPayload (i : Input) (w : WorkloadIn) (st : WState) (n : Nat) (client : Option Nat)
    (streams : List (String × Nat)) (nid : Nat) :
    List (String × Value) × Nat × List Draw × List (String × Nat) :=
  let seed := i.scenario.seed.getD 0
  let (fs, nid, pdraws, streams) := w.payload.foldl (fun (fs, nid, pdraws, streams) (f, pf) =>
    let pname := s!"payload:{w.id}:{f}"
    match pf with
    | .lit v => let (v, nid) := v.copy nid; (objInsert fs f v, nid, pdraws, streams)
    | .counter => (objInsert fs f (.num (↑n : Rat)), nid, pdraws, streams)
    | .sample d =>
      let (x, drs, streams) := sample i.scenario.seed streams pname d
      (objInsert fs f (.num (↑x : Rat)), nid, pdraws ++ drs, streams)
    | .choose vs ws =>
      let (r, dr, streams) := drawNext seed streams pname
      let (v, nid) := (vs.getD (Random.categorical r ws) .null).copy nid
      (objInsert fs f v, nid, pdraws ++ [dr], streams)) ([], nid, [], streams)
  let fs := objInsert fs w.requestField (.str s!"{w.id}#{n}")
  let fs := match client with
    | some c => objInsert (objInsert fs w.clientField (.str s!"{w.id}:{c}")) w.addressField (.str (addressOf w st c))
    | none => fs
  (fs, nid, pdraws, streams)

/-- Create the next arrival instant of an open workload, if any: its time (Poisson draws from
`arrival:<w>`, spent ones included), its batch size (`batch:<w>`), then per entry its client
(`client:<w>`, uniform pick) and payload fields in declaration order (`payload:<w>:<field>`).
Returns the workload state, the stream counters, the next sequence number and object identity,
the queue and the draws, in order. -/
def makeInstant (i : Input) (w : WorkloadIn) (st : WState) (streams : List (String × Nat))
    (seq nid : Nat) (q : List Entry) :
    WState × List (String × Nat) × Nat × Nat × List Entry × List Draw :=
  let full := match w.maxArrivals with
    | some m => decide (st.arrivals ≥ m)
    | none => false
  if st.cursor.done || full then ({ st with cursor := { st.cursor with done := true } }, streams, seq, nid, q, [])
  else
  let seed := i.scenario.seed.getD 0
  let aname := s!"arrival:{w.id}"
  let base := lookup streams aname
  let ex (k : Nat) : Nat := Random.sampleTable (Random.draw seed aname (base + k)) i.unitExp
  let horizon := i.scenario.horizon.getD 0
  let (t?, cur, used) := Work.nextTime (i.perSecond.getD 1) horizon w.phases w.period w.poisson ex
    (Work.fuelFor horizon w.phases) st.cursor 0
  let adraws : List Draw := (List.range used).map fun k =>
    { stream := aname, index := base + k, value := Random.draw seed aname (base + k) }
  let streams := (List.range used).foldl (fun s _ => bump s aname) streams
  match t? with
  | none => ({ st with cursor := cur }, streams, seq, nid, q, adraws)
  | some t =>
    let (b, bdraws, streams) := sample i.scenario.seed streams s!"batch:{w.id}" w.batch
    let b := max b 1
    let b := match w.maxArrivals with
      | some m => min b (m - st.arrivals)
      | none => b
    let (q, streams, seq, nid, draws) := (List.range b).foldl (fun (q, streams, seq, nid, draws) k =>
      let n := st.arrivals + k
      let (client, cdraws, streams) : Option Nat × List Draw × List (String × Nat) :=
        match w.clients with
        | none => (none, [], streams)
        | some cl =>
          if cl.roundRobin then (some (n % cl.count), [], streams)
          else
            let (r, dr, streams) := drawNext seed streams s!"client:{w.id}"
            (some (Random.index r cl.count), [dr], streams)
      let (fs, nid, pdraws, streams) := genPayload i w st n client streams nid
      let cname := client.map fun c => s!"{w.id}:{c}"
      let e : Entry :=
        { seq, time := t, scheduledAt := t, event := w.event, payload := .obj nid fs,
          source := .arrival w.id n cname, kind := .event, target := none, sender := none,
          routes := none, first := if k = 0 then some st.instants else none }
      (insertE q e, streams, seq + 1, nid + 1, draws ++ cdraws ++ pdraws)) (q, streams, seq, nid, [])
    let arrivals := st.arrivals + b
    let capped := match w.maxArrivals with
      | some m => decide (arrivals ≥ m)
      | none => false
    ({ st with instants := st.instants + 1, arrivals, cursor := if capped then { cur with done := true } else cur },
     streams, seq, nid, q, adraws ++ bdraws ++ draws)

/-- Draw the address group sizes (stream `groups:<w>`, each at least 1) until `left` users have
an address. -/
def drawGroups (seed : Option UInt64) (name : String) (d : Dist) :
    Nat → Nat → List Nat → List (String × Nat) → List Draw → List Nat × List (String × Nat) × List Draw
  | 0, _, gs, st, ds => (gs, st, ds)
  | fuel + 1, left, gs, st, ds =>
    if left = 0 then (gs, st, ds) else
    let (g, drs, st) := sample seed st name d
    let g := max g 1
    drawGroups seed name d fuel (left - min g left) (gs ++ [g]) st (ds ++ drs)

/-- A closed client `c` issues its next request at `t`, unless `t` is at or after the horizon
(then it stops): the arrival entry, then its `client-timeout` entry when the workload has a
`timeout`. -/
def issue (i : Input) (w : WorkloadIn) (st : WState) (c t : Nat) (streams : List (String × Nat))
    (seq nid : Nat) (q : List Entry) :
    WState × List (String × Nat) × Nat × Nat × List Entry × List Draw :=
  if t ≥ i.scenario.horizon.getD 0 then
    ({ st with clients := st.clients.set c none }, streams, seq, nid, q, [])
  else
  let n := st.arrivals
  let (fs, nid, drs, streams) := genPayload i w st n (some c) streams nid
  let cname := s!"{w.id}:{c}"
  let e : Entry :=
    { seq, time := t, scheduledAt := t, event := w.event, payload := .obj nid fs,
      source := .arrival w.id n (some cname), kind := .event, target := none, sender := none,
      routes := none }
  let q := insertE q e
  let (q, seq) := match w.timeout with
    | some to =>
      (insertE q { seq := seq + 1, time := t + to, scheduledAt := t + to, event := "", payload := .null,
                   source := .clientTimeout w.id n cname, kind := .clientTimeout w.id c n,
                   target := none, sender := none, routes := none }, seq + 2)
    | none => (q, seq + 1)
  ({ st with arrivals := n + 1, clients := st.clients.set c (some n) }, streams, seq, nid + 1, q, drs)

/-- A closed client `c` got its reply or gave up at `now`: it thinks (a draw from `think:<w>`)
and issues again. -/
def rethink (i : Input) (w : WorkloadIn) (st : WState) (c now : Nat) (streams : List (String × Nat))
    (seq nid : Nat) (q : List Entry) :
    WState × List (String × Nat) × Nat × Nat × List Entry × List Draw :=
  let (d, drs, streams) := sample i.scenario.seed streams s!"think:{w.id}" w.think
  let (st, streams, seq, nid, q, drs2) :=
    issue i w { st with clients := st.clients.set c none } c (now + d) streams seq nid q
  (st, streams, seq, nid, q, drs ++ drs2)

/-- The initial entries of a workload, after its address groups (`groups:<w>`): an open
workload's first instant; a closed workload's first issue per client in client order, each after
its start offset (`start:<w>`); a population's client instances, then per client its `start`
entry at a time from `start:<w>`, targeted at its instance. -/
def initialWorkload (i : Input) (c : Conf) (w : WorkloadIn) (st : WState) (seq nid : Nat) :
    Conf × WState × Nat × Nat × List Draw :=
  let (st, streams, gdraws) := match w.groupSize with
    | some d =>
      let users := (w.clients.map (fun (cl : ClientsIn) => cl.count)).getD 0
      let (gs, streams, ds) := drawGroups i.scenario.seed s!"groups:{w.id}" d users users [] c.streams []
      ({ st with groups := gs }, streams, ds)
    | none => (st, c.streams, [])
  let c := { c with streams }
  match w.kind with
  | .open_ =>
    let (st, streams, seq, nid, pending, ds) := makeInstant i w st c.streams seq nid c.pending
    ({ c with streams, pending }, st, seq, nid, gdraws ++ ds)
  | .closed =>
    let st := { st with clients := List.replicate w.population none }
    let (c, st, seq, nid, ds) := (List.range w.population).foldl (fun ((c, st, seq, nid, ds) : Conf × WState × Nat × Nat × List Draw) k =>
      let (t, d1, streams) := sample i.scenario.seed c.streams s!"start:{w.id}" w.start
      let (st, streams, seq, nid, pending, d2) := issue i w st k t streams seq nid c.pending
      ({ c with streams, pending }, st, seq, nid, ds ++ d1 ++ d2)) (c, st, seq, nid, [])
    (c, st, seq, nid, gdraws ++ ds)
  | .population =>
    match i.behavior? w.behavior with
    | none => (c, st, seq, nid, gdraws)
    | some b =>
      let keys := (List.range w.population).map fun k => Value.str s!"{w.id}:{k}"
      let c := { c with insts := c.insts.map fun (k, xs) => if k == b.id then (k, xs ++ keys) else (k, xs) }
      let c := keys.foldl (fun (c : Conf) v => c.setMachine (machineKey b v) (initialMachine b)) c
      let (c, seq, nid, ds) := (List.range w.population).foldl (fun ((c, seq, nid, ds) : Conf × Nat × Nat × List Draw) k =>
        let (t, d1, streams) := sample i.scenario.seed c.streams s!"start:{w.id}" w.start
        let c := { c with streams }
        if t ≥ i.scenario.horizon.getD 0 then (c, seq, nid, ds ++ d1) else
        let cname := s!"{w.id}:{k}"
        let fs := objInsert (objInsert [] w.clientField (.str cname)) w.addressField (.str (addressOf w st k))
        let e : Entry :=
          { seq, time := t, scheduledAt := t, event := w.event, payload := .obj nid fs,
            source := .arrival w.id k (some cname), kind := .event,
            target := some { behavior := b.id, inst := .str cname, incarnation := 0 }, sender := none,
            routes := none }
        ({ c with pending := insertE c.pending e }, seq + 1, nid + 1, ds ++ d1)) (c, seq, nid, [])
      (c, st, seq, nid, gdraws ++ ds)

/-- Set a workload's state. -/
def setW (ws : List (String × WState)) (id : String) (st : WState) : List (String × WState) :=
  ws.map fun (k, x) => if k == id then (k, st) else (k, x)

/-- Every created instant of every workload has the arrivals it was created with, and no more
than `maxArrivals`. -/
theorem makeInstant_arrivals_le (i : Input) (w : WorkloadIn) (st : WState) (streams : List (String × Nat))
    (seq nid : Nat) (q : List Entry) (m : Nat) (hm : w.maxArrivals = some m) (hst : st.arrivals ≤ m) :
    (makeInstant i w st streams seq nid q).1.arrivals ≤ m := by
  unfold makeInstant
  simp only [hm]
  split
  · exact hst
  · split
    · exact hst
    · simp only
      omega

/-- When the original first entry of instant `k` is taken as head and the workload has created
exactly `k + 1` instants, the next instant is created before anything else happens in the step. -/
def arrive (env : Env) (c : Config) (next : Conf) (nid : Nat) (head : Entry) :
    Config × Conf × Nat × List Draw :=
  match head.first, head.source with
  | some k, .arrival wid _ _ =>
    match env.input.workloads.find? (·.id == wid), next.workloads.find? (·.1 == wid) with
    | some w, some (_, st) =>
      if st.instants == k + 1 then
        let (st, streams, seq, nid, pending, drs) := makeInstant env.input w st next.streams c.seq nid next.pending
        ({ c with seq }, { next with streams, pending, workloads := setW next.workloads wid st }, nid, drs)
      else (c, next, nid, [])
    | _, _ => (c, next, nid, [])
  | _, _ => (c, next, nid, [])

/-- The delivery of a closed workload's `reply` event: the client whose outstanding request id
equals the entry's request field gets its answer, its `client-timeout` entry is removed, and it
thinks and issues again. Workloads in input order. -/
def replies (env : Env) (head : Entry) (c : Conf) (seq nid : Nat) : Conf × Nat × Nat × List Draw :=
  let reqOf (w : WorkloadIn) : Option String := match head.payload with
    | .obj _ fs => match objGet? fs w.requestField with
      | some (.str x) => some x
      | _ => none
    | _ => none
  env.input.workloads.foldl (fun (c, seq, nid, drs) w =>
    if w.kind != .closed || w.reply != head.event then (c, seq, nid, drs) else
    match reqOf w, c.workloads.find? (·.1 == w.id) with
    | some r, some (_, st) =>
      match st.clients.findIdx? (fun o => match o with
          | some n => s!"{w.id}#{n}" == r
          | none => false) with
      | some k =>
        let n := (st.clients.getD k none).getD 0
        let q := c.pending.filter fun e => match e.kind with
          | .clientTimeout w' k' n' => !(w' == w.id && k' == k && n' == n)
          | _ => true
        let (st, streams, seq, nid, pending, ds) := rethink env.input w st k c.time c.streams seq nid q
        ({ c with streams, pending, workloads := setW c.workloads w.id st }, seq, nid, drs ++ ds)
      | none => (c, seq, nid, drs)
    | _, _ => (c, seq, nid, drs)) (c, seq, nid, [])

/-! ## The step -/


inductive StepResult where
  | idle
  | stopped
  | committed (rec : Step2) (next : Config)
  | failed (rec : Step2)

def blank (index : Nat) (head : Entry) (kind : Kind2) (config : Conf) : Step2 :=
  { index, time := head.time, kind, head, fired := [], ignored := [], faults := [], responsible := [],
    resources := [], draws := [], config, error := none }

def responsibleOf (i : Input) (event : String) (fired : List Fired2) (faults : List FaultRecord) :
    List String :=
  let add (acc : List String) (x : String) := if acc.contains x then acc else acc ++ [x]
  let acc := fired.foldl (fun acc w =>
    let acc := add (add acc w.base.transition) w.base.behavior
    match (i.behavior? w.base.behavior).bind (·.subject) with
    | some subj => add acc subj
    | none => acc) (if event == "" then [] else [event])
  faults.foldl (fun acc f => add acc f.fault) acc

/-- The copies of the machines' variables, numbering their objects from `n`, with the copies so far
newest first in `acc`: a tail call per machine, so the stack does not grow with the instance count
(claim `simultaneous-firings-bounded-stack`). -/
def copyMachines : List (String × Machine) → Nat → (acc : List (String × Machine) := []) → List (String × Machine) × Nat
  | [], n, acc => (acc.reverse, n)
  | (id, m) :: ms, n, acc =>
    let (vars, n1) := Value.copyFields m.vars n
    copyMachines ms n1 ((id, { m with vars }) :: acc)

/-- The copies of the pending entries' payloads (as `copyMachines`: a tail call per entry). -/
def copyPending : List Entry → Nat → (acc : List Entry := []) → List Entry × Nat
  | [], n, acc => (acc.reverse, n)
  | p :: ps, n, acc =>
    let (payload, n1) := p.payload.copy n
    copyPending ps n1 ({ p with payload } :: acc)

/-- The copies of the machines' variables by structural recursion, as `copyMachines` was defined
before it took an accumulator: the definition its result is proved equal to (`copyMachines_eq`). -/
def copyMachinesRec : List (String × Machine) → Nat → List (String × Machine) × Nat
  | [], n => ([], n)
  | (id, m) :: ms, n =>
    let (vars, n1) := Value.copyFields m.vars n
    let (rest, n2) := copyMachinesRec ms n1
    ((id, { m with vars }) :: rest, n2)

/-- The copies of the pending entries' payloads by structural recursion (as `copyMachinesRec`). -/
def copyPendingRec : List Entry → Nat → List Entry × Nat
  | [], n => ([], n)
  | p :: ps, n =>
    let (payload, n1) := p.payload.copy n
    let (rest, n2) := copyPendingRec ps n1
    ({ p with payload } :: rest, n2)

theorem copyMachines_acc : ∀ (ms : List (String × Machine)) (n : Nat) (acc : List (String × Machine)),
    copyMachines ms n acc = (acc.reverse ++ (copyMachinesRec ms n).1, (copyMachinesRec ms n).2)
  | [], n, acc => by simp [copyMachines, copyMachinesRec]
  | (id, m) :: ms, n, acc => by
    simp only [copyMachines, copyMachinesRec, copyMachines_acc ms, List.reverse_cons, List.append_assoc,
      List.singleton_append]

theorem copyPending_acc : ∀ (ps : List Entry) (n : Nat) (acc : List Entry),
    copyPending ps n acc = (acc.reverse ++ (copyPendingRec ps n).1, (copyPendingRec ps n).2)
  | [], n, acc => by simp [copyPending, copyPendingRec]
  | p :: ps, n, acc => by
    simp only [copyPending, copyPendingRec, copyPending_acc ps, List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-- **The accumulator copy is the recursive copy** it replaced (claim `simultaneous-firings-bounded-stack`). -/
theorem copyMachines_eq (ms : List (String × Machine)) (n : Nat) : copyMachines ms n = copyMachinesRec ms n := by
  simp [copyMachines_acc]

/-- **The accumulator copy of the pending entries is the recursive copy** it replaced. -/
theorem copyPending_eq (ps : List Entry) (n : Nat) : copyPending ps n = copyPendingRec ps n := by
  simp [copyPending_acc]

/-- The deep copy of a configuration (machines, then pending payloads), as in format 1. -/
def Conf.copy (c : Conf) (n : Nat) : Conf × Nat :=
  let (machines, n1) := copyMachines c.machines n
  let (pending, n2) := copyPending c.pending n1
  ({ c with machines, pending }, n2)

def attemptOf (c : Config) (ev : String) : Nat := (lookupNat c.attempts ev).getD 0 + 1

def faultMatches (kind ev : String) (attempt time : Nat) (f : FaultIn) : Bool :=
  f.isKind kind && f.event == some ev && f.occurrence.matches attempt && f.actsAt time

/-- A fault that keeps the head from being delivered: `drop-event`, or `lose-event` (an
at-most-once message lost between its sender's commit and dispatch), which acts the same. -/
def dropMatches (ev : String) (attempt time : Nat) (f : FaultIn) : Bool :=
  faultMatches "drop-event" ev attempt time f || faultMatches "lose-event" ev attempt time f

/-- A fault that delivers the head later: `delay-event`, or `retry-event` (an at-least-once
message delivered after failed dispatches, `by` being the backoff the shell computed). -/
def delayMatches (ev : String) (attempt time : Nat) (f : FaultIn) : Bool :=
  faultMatches "delay-event" ev attempt time f || faultMatches "retry-event" ev attempt time f

/-- The effect a delivery-preventing or delaying fault records. -/
def dropEffect (f : FaultIn) : FaultEffect := if f.isKind "lose-event" then .other "lost" else .dropped

def delayEffect (f : FaultIn) : FaultEffect := if f.isKind "retry-event" then .other "retried" else .delayed

/-- After a delivery that committed, a matching `duplicate-event` fault that has not acted on this
entry (or the entry it was copied from) yet queues a copy of the head, `by` later, with the next
sequence number after the step's own entries: the second delivery of an at-least-once message
whose sender stopped between dispatching it and recording that (WG-4903). The copy keeps the head's
routes, target and source, and is never duplicated again by the same fault. -/
def duplicateAfter (env : Env) (c : Config) (head : Entry) (attempt : Nat) (already : List String) :
    StepResult → StepResult
  | .committed rec next =>
    match env.faults.find? (fun f => faultMatches "duplicate-event" head.event attempt head.time f &&
        !already.contains f.id) with
    | none => .committed rec next
    | some d =>
      if head.time + d.delayBy ≥ two53 then
        .failed { blank c.taken head .deliver c.conf with responsible := [head.event], error := some "Value time exceeds 2^53." }
      else
      let (payload, nid) := head.payload.copy next.nid
      let copy : Entry := { head with seq := next.seq, time := head.time + d.delayBy, payload, first := none,
                                      copyOf := some (head.copyOf.getD head.seq) }
      let conf := { next.conf with pending := insertE next.conf.pending copy }
      let recs := rec.faults ++ [{ fault := d.id, effect := .other "duplicated" }]
      .committed { rec with config := conf, faults := recs,
                            responsible := if rec.responsible.contains d.id then rec.responsible else rec.responsible ++ [d.id] }
        { next with conf, seq := next.seq + 1, nid, delayedBy := (next.seq, already ++ [d.id]) :: next.delayedBy }
  | r => r

def injectedOf : Src → List FaultRecord
  | .fault f => [{ fault := f, effect := .injected }]
  | _ => []

/-- A step that ends with settling: the records and the next semantic configuration. -/
def finish (env : Env) (c : Config) (head : Entry) (kind : Kind2) (fired : List Fired2)
    (ignored : List Ignored2) (faults : List FaultRecord) (draws : List Draw) (ops : List (String × Op))
    (touched : List String) (st : Settle) (attempts : List (String × Nat)) (pre : List ResRecord)
    (lrecs : List LinkRec := []) :
    StepResult :=
  match settle env ops touched st with
  | .error msg =>
    .failed { blank c.taken head kind c.conf with responsible := [head.event].filter (· != ""), error := some msg }
  | .ok st =>
    .committed
      { blank c.taken head kind st.conf with
        fired, ignored, faults, responsible := responsibleOf env.input head.event fired faults,
        resources := pre ++ st.recs, draws := draws ++ st.draws, links := lrecs }
      { c with conf := st.conf, seq := st.seq, nid := st.nid, attempts, taken := c.taken + 1 }

/-- After a delivery that did not fail: closed clients receive their replies. -/
def afterDeliver (env : Env) (head : Entry) : StepResult → StepResult
  | .committed rec next =>
    let (conf, seq, nid, drs) := replies env head next.conf next.seq next.nid
    .committed { rec with config := conf, draws := rec.draws ++ drs } { next with conf, seq, nid }
  | r => r

def setAssoc {β} (xs : List (String × β)) (k : String) (v : β) : List (String × β) :=
  if xs.any (·.1 == k) then xs.map fun (k', x) => if k' == k then (k', v) else (k', x) else xs ++ [(k, v)]

/-- Stop one instance (docs/simulation.md, "crash-instance"): it is marked down and its incarnation raised;
its timers go; its waiting requests and their wait-timeout and wake entries go (recorded refused, reason
crash, no event); its requests in service end, their service-done entries go and their units are
released, and so are the units it holds by acquire (recorded released, reason crash). Returns the new
incarnation, or none when the instance does not exist or is already down (nothing is removed). -/
def crashOne (env : Env) (fid : String) (b : BehaviorIn) (inst : Value) (next : Conf) :
    Option (Nat × Conf × List ResRecord × List String) :=
  let mk := machineKey b inst
  let present := (next.instsOf b.id).any fun v => Json.write v == Json.write inst
  if !present || next.isDown mk then none else
  let now := next.time
  let inc := next.incOf mk + 1
  let next := { next with down := next.down ++ [mk], incs := setAssoc next.incs mk inc,
                          crashedBy := setAssoc next.crashedBy mk fid }
  let pre := mk ++ "/"
  let next := { next with pending := next.pending.filter fun e => !(e.timer.any fun (t : String) => t.startsWith pre) }
  let (next, rrecs, touched) := env.input.resources.foldl (fun (cf, rrecs, touched) d =>
    match cf.resource? d.id with
    | none => (cf, rrecs, touched)
    | some s =>
      let waits := s.waiting.filter (·.owner == mk)
      let mine := s.holds.filter (·.owner == mk)
      if waits.isEmpty && mine.isEmpty then (cf, rrecs, touched) else
      let wids := waits.map (·.id)
      let sids := mine.filterMap (·.req)
      let cf := cf.setResource d.id { s with waiting := s.waiting.filter (·.owner != mk), holds := s.holds.filter (·.owner != mk) }
      let cf := { cf with pending := cf.pending.filter fun e => match e.kind with
        | .waitTimeout r i | .wake r i => !(r == d.id && wids.contains i)
        | .serviceDone r q _ _ => !(r == d.id && sids.contains q.id)
        | _ => true }
      let recs := waits.map (fun r => { resRec d.id d r "refused" now with waited := some (now - r.since), reason := some "crash" })
        ++ mine.map (fun h => ({ resource := d.id, cls := classId d h.cls, request := h.req, action := "released", atTime := now,
                                  waited := none, served := none, reason := some "crash", units := some h.units } : ResRecord))
      (cf, rrecs ++ recs, if touched.contains d.id then touched else touched ++ [d.id])) (next, [], [])
  some (inc, next, rrecs, touched)

/-- The instances a crash fault stops, in order: a `crash-instance` its one instance; a `crash-node` each
member, a member that names no instance standing for every instance of its behavior at the crash. -/
def crashTargets (env : Env) (next : Conf) (f : FaultIn) : List (BehaviorIn × Value) :=
  if f.isKind "crash-node" then
    f.members.flatMap fun (bid, oi) => match env.input.behavior? bid with
      | some b => match oi with
        | some v => [(b, v)]
        | none => (next.instsOf bid).map (b, ·)
      | none => []
  else match f.behavior.bind env.input.behavior? with
    | some b => [(b, f.inst)]
    | none => []

/-- A crash fault acts (docs/simulation.md, "crash-instance", "crash-node"): each of its instances stops,
in order; when one at least did, the restart is drawn once (stream `restart:<fault>`) and each comes back
at that delay, and the notify event is broadcast (payload `{behavior, instance}`, or `{node}` for a node);
the touched resources settle. -/
def crashStep (env : Env) (c : Config) (next : Conf) (nid : Nat) (head : Entry) (f : FaultIn) : StepResult :=
  let rec0 : FaultRecord := { fault := f.id, effect := .other "crashed" }
  let now := next.time
  let (next, crashed, rrecs, touched) := (crashTargets env next f).foldl (fun (cf, crashed, rrecs, touched) (b, v) =>
    match crashOne env f.id b v cf with
    | none => (cf, crashed, rrecs, touched)
    | some (inc, cf, rs, ts) => (cf, crashed ++ [(b, v, inc)], rrecs ++ rs, touched ++ ts.filter (!touched.contains ·)))
    (next, [], [], [])
  if crashed.isEmpty then
    .committed { blank c.taken head .faultEdge next with faults := [rec0], responsible := [f.id] }
      { c with conf := next, nid, taken := c.taken + 1 }
  else
  let (seq, next, drs, err) := match f.restartAfter with
    | none => (c.seq, next, [], none)
    | some d =>
      let (delay, drs, streams) := sample env.input.scenario.seed next.streams s!"restart:{f.id}" d
      if now + delay ≥ two53 then (c.seq, next, drs, some "Value time exceeds 2^53.") else
      let (seq, pending) := crashed.foldl (fun (seq, q) ((b, v, inc) : BehaviorIn × Value × Nat) =>
        (seq + 1, insertE q { seq, time := now + delay, scheduledAt := now + delay, event := "", payload := .null,
                              source := .fault f.id, kind := .restart f.id b.id v inc, target := none, sender := none,
                              routes := none })) (c.seq, next.pending)
      (seq, { next with streams, pending }, drs, none)
  match err with
  | some msg => .failed { blank c.taken head .faultEdge c.conf with error := some msg }
  | none =>
  let (seq, nid, next) := match f.notify with
    | none => (seq, nid, next)
    | some ev =>
      let payload : Value := match f.node with
        | some n => .obj nid [("node", .str n)]
        | none => .obj nid [("behavior", .str (f.behavior.getD "")), ("instance", (f.inst.copy 0).1)]
      let e : Entry := { seq, time := now, scheduledAt := now, event := ev, payload,
                         source := .fault f.id, kind := .event, target := none, sender := none, routes := some [] }
      (seq + 1, nid + 1, { next with pending := insertE next.pending e })
  match finish env { c with seq } head .faultEdge [] [] [rec0] drs [] touched
      { conf := next, seq, nid, draws := [], recs := [] } c.attempts rrecs with
  | .committed r n => .committed { r with responsible := [f.id] } n
  | r => r

/-- The restart of a crashed instance: up again in its initial state, if it is still down at the incarnation
its crash set (an overlapping crash does not restart it early); otherwise nothing. -/
def restartStep (env : Env) (c : Config) (next : Conf) (nid : Nat) (head : Entry) (fid bid : String) (inst : Value)
    (inc : Nat) : StepResult :=
  match env.input.behavior? bid with
  | none => .committed (blank c.taken head .faultEdge next) { c with conf := next, nid, taken := c.taken + 1 }
  | some b =>
  let mk := machineKey b inst
  if next.isDown mk && next.incOf mk == inc then
    let next := { next with down := next.down.filter (· != mk) }
    let next := next.setMachine mk (initialMachine b)
    .committed { blank c.taken head .faultEdge next with faults := [{ fault := fid, effect := .other "restarted" }], responsible := [fid] }
      { c with conf := next, nid, taken := c.taken + 1 }
  else .committed (blank c.taken head .faultEdge next) { c with conf := next, nid, taken := c.taken + 1 }

def stepHead (env : Env) (c : Config) (next : Conf) (nid : Nat) (head : Entry) : StepResult :=
  let skip := StepResult.committed (blank c.taken head .faultEdge next) { c with conf := next, nid, taken := c.taken + 1 }
  match head.kind with
  | .crash fid =>
    match env.faults.find? (·.id == fid) with
    | some f => crashStep env c next nid head f
    | none => skip
  | .restart fid bid inst inc => restartStep env c next nid head fid bid inst inc
  | .faultEdge fid on =>
    let active := env.faults.filterMap fun f =>
      if f.window.isSome && ((f.id == fid && on) || (f.id != fid && next.active.contains f.id)) then some f.id
      else none
    let next := { next with active }
    match env.faults.find? (·.id == fid) with
    | none => .committed (blank c.taken head .faultEdge next) { c with conf := next, nid, taken := c.taken + 1 }
    | some f =>
      let name := match f.kind with
        | some "set-capacity" => "capacity"
        | some "set-class-limit" => "limit"
        | some "collapse-classes" => "collapsed"
        | some "scale-demand" => "scaled"
        | _ => "replaced"
      let recs : List FaultRecord := [{ fault := fid, effect := .other name }]
      match f.resource.bind env.input.resource? with
      | some d =>
        let next := match next.resource? d.id with
          | some s => next.setResource d.id { s with capacity := effCapacity env.faults active d }
          | none => next
        finish env c head .faultEdge [] [] recs [] [] [d.id]
          { conf := next, seq := c.seq, nid, draws := [], recs := [] } c.attempts []
      | none =>
        .committed { blank c.taken head .faultEdge next with faults := recs, responsible := [fid] }
          { c with conf := next, nid, taken := c.taken + 1 }
  | .linkDone lid k _ =>
    let skip := StepResult.committed (blank c.taken head .linkDone next) { c with conf := next, nid, taken := c.taken + 1 }
    match env.input.links.find? (·.id == lid) with
    | none => skip
    | some l =>
      let q := next.lqueue lid k
      match q.inTransfer with
      | none => skip
      | some m =>
        let now := next.time
        let s0 : FireState := { next := next.setLQueue lid k { q with inTransfer := none }, seq := c.seq, nid,
                                draws := [], ops := [], lrecs := [linkRec lid k m "transferred" now] }
        let r : Except String FireState := do
          let s ← propagate env.input l k m now s0
          let q := s.next.lqueue lid k
          match q.waiting with
          | m' :: rest => startTransfer env.input l k m' now { s with next := s.next.setLQueue lid k { q with waiting := rest } }
          | [] => pure s
        match r with
        | .error msg => .failed { blank c.taken head .linkDone c.conf with error := some msg }
        | .ok s =>
          .committed { blank c.taken head .linkDone s.next with draws := s.draws, links := s.lrecs }
            { c with conf := s.next, seq := s.seq, nid := s.nid, taken := c.taken + 1 }
  | .clientTimeout wid k n =>
    match env.input.workloads.find? (·.id == wid), next.workloads.find? (·.1 == wid) with
    | some w, some (_, st) =>
      if st.clients.getD k none == some n then
        let (st, streams, seq, nid, pending, drs) :=
          rethink env.input w st k next.time next.streams c.seq nid next.pending
        let next := { next with streams, pending, workloads := setW next.workloads wid st }
        .committed { blank c.taken head .clientTimeout next with draws := drs }
          { c with conf := next, seq, nid, taken := c.taken + 1 }
      else .committed (blank c.taken head .clientTimeout next) { c with conf := next, nid, taken := c.taken + 1 }
    | _, _ => .committed (blank c.taken head .clientTimeout next) { c with conf := next, nid, taken := c.taken + 1 }
  | .serviceDone res r waited served =>
    match env.input.resource? res, next.resource? res with
    | some d, some s =>
      let next := next.setResource res { s with holds := Res.endService r.id s.holds }
      let st : Settle := { conf := next, seq := c.seq, nid, draws := [], recs := [] }
      let st := answer st res d r r.info.thenEv "completed"
        [("waited", .num (↑waited : Rat)), ("served", .num (↑served : Rat))]
      finish env c head .serviceDone [] [] [] [] [] [res] st c.attempts
        [{ resRec res d r "completed" next.time with waited := some waited, served := some served }]
    | _, _ => .committed (blank c.taken head .serviceDone next) { c with conf := next, nid, taken := c.taken + 1 }
  | .waitTimeout res rid =>
    match env.input.resource? res, next.resource? res with
    | some d, some s =>
      match s.waiting.find? (·.id == rid) with
      | none => .committed (blank c.taken head .waitTimeout next) { c with conf := next, nid, taken := c.taken + 1 }
      | some r =>
        let next := next.setResource res { s with waiting := s.waiting.filter (·.id != rid) }
        -- a request timed out while being woken leaves no wake step behind
        let next := { next with pending := removeTimeout res rid next.pending }
        let st : Settle := { conf := next, seq := c.seq, nid, draws := [], recs := [] }
        let waited := next.time - r.since
        let st := match r.info.refused with
          | some ev => answer st res d r ev "refused" [("waited", .num (↑waited : Rat)), ("reason", .str "timeout")]
          | none => st
        finish env c head .waitTimeout [] [] [] [] [] [res] st c.attempts
          [{ resRec res d r "timed-out" next.time with waited := some waited, reason := some "timeout" }]
    | _, _ => .committed (blank c.taken head .waitTimeout next) { c with conf := next, nid, taken := c.taken + 1 }
  | .wake res rid =>
    match env.input.resource? res, next.resource? res with
    | some d, some s =>
      let de := effDecl env.faults next.active d
      let (s', out) := Res.wakeOne de s rid
      let next := next.setResource res s'
      let st : Settle := { conf := next, seq := c.seq, nid, draws := [], recs := [] }
      match out with
      | .gone => .committed (blank c.taken head .wake next) { c with conf := next, nid, taken := c.taken + 1 }
      | .granted r occ =>
        match applyGrants env res d [.granted r occ] st with
        | .error msg => .failed { blank c.taken head .wake c.conf with error := some msg }
        | .ok st => finish env c head .wake [] [] [] [] [] [res] st c.attempts []
      | .requeued r =>
        finish env c head .wake [] [] [] [] [] [res] st c.attempts [resRec res d r "requeued" next.time]
    | _, _ => .committed (blank c.taken head .wake next) { c with conf := next, nid, taken := c.taken + 1 }
  | .event =>
    let ev := head.event
    -- Routes are decided when the entry is first taken as head (ORDER: before drop and delay).
    let routed : Except String (Entry × Conf × Conf × List Draw) :=
      match head.routes, head.target with
      | none, none => do
        let (rs, next', drs) ← decideRoutes env next head
        -- the start-of-step view gains the keyed instances the routes created
        let cur := { c.conf with insts := next'.insts, machines := c.conf.machines ++ next'.machines.filter fun (k, _) =>
                                   !(c.conf.machines.any (·.1 == k)) }
        let incs := rs.filterMap fun (bid, v) => (env.input.behavior? bid).map fun b => (bid, next'.incOf (machineKey b v))
        pure ({ head with routes := some rs, routeIncs := incs }, next', cur, drs)
      | _, some a =>
        -- a scenario step's target takes the incarnation current when it is first taken as head
        if (head.source matches .scenario _) && head.copyOf.isNone then
          let inc := ((env.input.behavior? a.behavior).map fun b => next.incOf (machineKey b a.inst)).getD 0
          pure ({ head with target := some { a with incarnation := inc } }, next, c.conf, [])
        else pure (head, next, c.conf, [])
      | _, _ => pure (head, next, c.conf, [])
    match routed with
    | .error msg =>
      .failed { blank c.taken head .deliver c.conf with responsible := [ev], error := some msg }
    | .ok (head, next, cur, rdraws) =>
    let attempt := attemptOf c ev
    let attempts := (ev, attempt) :: c.attempts.filter (·.1 != ev)
    match env.faults.filter (dropMatches ev attempt head.time) with
    | d :: ds =>
      let recs := (d :: ds).map fun f => { fault := f.id, effect := dropEffect f }
      .committed
        { blank c.taken head .drop next with faults := recs, draws := rdraws, responsible := responsibleOf env.input ev [] recs }
        { c with conf := next, nid, attempts, taken := c.taken + 1 }
    | [] =>
      let already := (lookupSeq c.delayedBy head.seq).getD []
      match env.faults.find? (fun f => delayMatches ev attempt head.time f && !already.contains f.id) with
      | some d =>
        if head.time + d.delayBy ≥ two53 then
          .failed { blank c.taken head .delay c.conf with responsible := [ev], error := some "Value time exceeds 2^53." }
        else
        let (payload, nid') := head.payload.copy nid
        let copy : Entry := { head with seq := c.seq, time := head.time + d.delayBy, payload, first := none,
                                        copyOf := some (head.copyOf.getD head.seq) }
        let next := { next with pending := insertE next.pending copy }
        let recs := [{ fault := d.id, effect := delayEffect d }]
        .committed
          { blank c.taken head .delay next with faults := recs, draws := rdraws, responsible := responsibleOf env.input ev [] recs }
          { c with conf := next, seq := c.seq + 1, nid := nid', attempts, delayedBy := (c.seq, already ++ [d.id]) :: c.delayedBy, taken := c.taken + 1 }
      | none =>
        -- a targeted entry whose instance is down, or which was made for an earlier incarnation of it
        let unreachable : Option FaultRecord := match head.target with
          | some a => (env.input.behavior? a.behavior).bind fun b =>
            let mk := machineKey b a.inst
            if next.isDown mk then some { fault := next.crashOf mk, effect := .other "crashed" }
            else if a.incarnation != next.incOf mk then some { fault := next.crashOf mk, effect := .other "stale" }
            else none
          | none => none
        match unreachable with
        | some rec =>
          .committed
            { blank c.taken head .drop next with faults := [rec], draws := rdraws, responsible := [ev] }
            { c with conf := next, nid, attempts, taken := c.taken + 1 }
        | none =>
        -- pause-instance: a copy of the entry for each paused recipient, targeted at it, at the pause's end
        let deferTo (b : BehaviorIn) (v : Value) (p : FaultIn) (seq nid : Nat) (q : List Entry) : List Entry × Nat :=
          let (payload, nid) := head.payload.copy nid
          let copy : Entry := { head with seq, time := pauseEnd p, payload, first := none, routes := none, routeIncs := [],
                                          target := some { behavior := b.id, inst := v, incarnation := next.incOf (machineKey b v) },
                                          copyOf := some (head.copyOf.getD head.seq) }
          (insertE q copy, nid)
        match head.target.bind (fun a => (env.input.behavior? a.behavior).bind fun b => (pauseOf env head.time b a.inst).map (b, a.inst, ·)) with
        | some (b, v, p) =>
          let (pending, nid') := deferTo b v p c.seq nid next.pending
          let recs := [{ fault := p.id, effect := .other "paused" }]
          .committed
            { blank c.taken head .delay { next with pending } with faults := recs, draws := rdraws, responsible := [p.id] }
            { c with conf := { next with pending }, seq := c.seq + 1, nid := nid', attempts,
                     delayedBy := (c.seq, already) :: c.delayedBy, taken := c.taken + 1 }
        | none =>
        let paused : List (BehaviorIn × Value × FaultIn) := if head.target.isSome then [] else
          env.behaviors.flatMap fun b => match addressed cur head b with
            | .insts vs => vs.filterMap fun v => (pauseOf env head.time b v).map (b, v, ·)
            | _ => []
        let (pending, seq, nid, delayedBy) := paused.foldl (fun (q, seq, nid, db) (b, v, p) =>
          let (q, nid) := deferTo b v p seq nid q
          (q, seq + 1, nid, (seq, already) :: db)) (next.pending, c.seq, nid, c.delayedBy)
        let next := { next with pending }
        let c := { c with seq, delayedBy }
        let precs : List FaultRecord := paused.map fun (_, _, p) => { fault := p.id, effect := .other "paused" }
        let skip := paused.map fun (b, v, _) => machineKey b v
        let r : Except String (List Fired2 × List Ignored2 × List FaultRecord × FireState) := do
          let (ws, igs, recs) ← chooseAll env cur head skip env.behaviors
          let (fired, s) ← fireAll env cur head ws { next, seq := c.seq, nid, draws := [], ops := [] }
          pure (fired, igs, recs, s)
        match r with
        | .error msg =>
          .failed { blank c.taken head .deliver c.conf with responsible := [ev], error := some msg }
        | .ok (fired, ignored, recs, s) =>
          duplicateAfter env c head attempt already <| afterDeliver env head <|
            finish env c head .deliver fired ignored (injectedOf head.source ++ precs ++ recs) (rdraws ++ s.draws)
            s.ops [] { conf := s.next, seq := s.seq, nid := s.nid, draws := [], recs := [] } attempts [] s.lrecs

/-- Put the arrival draws of a step first among its draws. -/
def withDraws (ds : List Draw) : StepResult → StepResult
  | .committed r n => .committed { r with draws := ds ++ r.draws } n
  | .failed r => .failed { r with draws := ds ++ r.draws }
  | r => r

def step (env : Env) (c : Config) : StepResult :=
  match c.conf.pending with
  | [] => .idle
  | h :: _ =>
    if (env.input.scenario.stopAt.map (fun x => decide (h.time > x))).getD false then .stopped else
    let (copy, nid) := c.conf.copy c.nid
    match copy.pending with
    | [] => .idle
    | head :: rest =>
      let (c, next, nid, adraws) := arrive env c { copy with pending := rest, time := head.time } nid head
      withDraws adraws (stepHead env c next nid head)

/-! ## Runs -/

inductive Outcome2 where
  | running | quiescent | stepLimit | error | stopped
  deriving DecidableEq, Inhabited

def Outcome2.name : Outcome2 → String
  | .running => "running" | .quiescent => "quiescent" | .stepLimit => "step-limit"
  | .error => "error" | .stopped => "stopped"

/-- A run, keeping its steps in `kept`: the definition keeps every step record (`List Step2`, newest
first); the implementation of a run whose output is metrics only folds them into its measured
outputs instead (`Exegra.V2.Stream`). -/
structure RunS (σ : Type) where
  config : Config
  kept : σ
  outcome : Outcome2
  /-- The number of steps taken, kept so that a step does not walk the list. -/
  count : Nat := 0

/-- The run with its kept steps mapped by `f`. -/
def RunS.mapKept (f : σ → τ) (r : RunS σ) : RunS τ :=
  { config := r.config, kept := f r.kept, outcome := r.outcome, count := r.count }

/-- One step of the run, its record given to `push`. -/
def advance (push : σ → Step2 → σ) (env : Env) (bound : Nat) (r : RunS σ) : RunS σ :=
  match step env r.config with
  | .idle => { r with outcome := .quiescent }
  | .stopped => { r with outcome := .stopped }
  | .committed rec next =>
    { config := next, kept := push r.kept rec, count := r.count + 1,
      outcome :=
        if next.conf.pending.isEmpty then .quiescent
        else if r.count + 1 ≥ bound then .stepLimit
        else .running }
  | .failed rec => { r with kept := push r.kept rec, count := r.count + 1, outcome := .error }

def loop (push : σ → Step2 → σ) (env : Env) (bound : Nat) : Nat → RunS σ → RunS σ
  | 0, r => r
  | fuel + 1, r => if r.outcome = .running then loop push env bound fuel (advance push env bound r) else r

/-- What a run keeps does not change how it runs: mapping the kept steps by a map `f` that turns
`push₁` into `push₂` before the run is mapping them after it. -/
theorem advance_mapKept {σ τ : Type} (push₁ : σ → Step2 → σ) (push₂ : τ → Step2 → τ) (f : σ → τ)
    (hf : ∀ k st, f (push₁ k st) = push₂ (f k) st) (env : Env) (bound : Nat) (r : RunS σ) :
    advance push₂ env bound (r.mapKept f) = (advance push₁ env bound r).mapKept f := by
  unfold advance RunS.mapKept
  split <;> simp_all

theorem loop_mapKept {σ τ : Type} (push₁ : σ → Step2 → σ) (push₂ : τ → Step2 → τ) (f : σ → τ)
    (hf : ∀ k st, f (push₁ k st) = push₂ (f k) st) (env : Env) (bound : Nat) :
    ∀ (fuel : Nat) (r : RunS σ), loop push₂ env bound fuel (r.mapKept f) = (loop push₁ env bound fuel r).mapKept f
  | 0, r => rfl
  | fuel + 1, r => by
    simp only [loop]
    rw [show (r.mapKept f).outcome = r.outcome from rfl]
    split
    · rw [advance_mapKept push₁ push₂ f hf, loop_mapKept push₁ push₂ f hf env bound fuel]
    · rfl

/-- The initial configuration: instances, machines, resources, the scenario's steps then the
injected faults. -/
def initialConf (i : Input) (faults : List FaultIn) : Conf × Nat × List Draw :=
  let insts := i.behaviors.map fun b => (b.id, match b.instances with
    | .single => [Value.num 0]
    | .count n => (List.range n).map fun (k : Nat) => Value.num (k : Rat)
    | .keyed .. => [])
  let insts := insts.foldl (fun acc (k, v) => if acc.any (·.1 == k) then acc else acc ++ [(k, v)]) []
  let machines := insts.flatMap fun (bid, vs) =>
    match i.behavior? bid with
    | some b => vs.map fun v => (machineKey b v, initialMachine b)
    | none => []
  let mk (n : Nat) (time : Nat) (event : String) (payload : Value) (source : Src)
      (target : Option Addr) : Entry :=
    { seq := n, time, scheduledAt := time, event, payload, source, kind := .event, target,
      sender := none, routes := none }
  let (q, n) := i.scenario.steps.foldl (fun (q, n) st =>
    let target := st.target.map fun (b, v) => { behavior := b, inst := v, incarnation := 0 }
    (insertE q (mk n st.time st.event st.payload (.scenario n) target), n + 1)) ([], 0)
  let (q, n) := (faults.filter (·.isKind "inject-event")).foldl (fun (q, n) f =>
    (insertE q (mk n f.injectAt (f.event.getD "") f.payload (.fault f.id) none), n + 1)) (q, n)
  -- the edges of windowed resource faults, in `faults` order: `at`, then `until`
  let edge (n t : Nat) (f : FaultIn) (on : Bool) : Entry :=
    { seq := n, time := t, scheduledAt := t, event := "", payload := .null, source := .fault f.id,
      kind := .faultEdge f.id on, target := none, sender := none, routes := none }
  let (q, n) := (faults.filter (·.isResourceKind)).foldl (fun (q, n) f =>
    match f.window with
    | some (a, some u) => (insertE (insertE q (edge n a f true)) (edge (n + 1) u f false), n + 2)
    | some (a, none) => (insertE q (edge n a f true), n + 1)
    | none => (q, n)) (q, n)
  -- the crashes, in `faults` order
  let (q, n) := (faults.filter (·.isCrash)).foldl (fun (q, n) f =>
    (insertE q { seq := n, time := f.crashAt, scheduledAt := f.crashAt, event := "", payload := .null,
                 source := .fault f.id, kind := .crash f.id, target := none, sender := none, routes := none }, n + 1)) (q, n)
  let c : Conf :=
    { time := 0, machines, insts, pending := q,
      resources := i.resources.map fun d => (d.id, { capacity := effCapacity faults [] d, holds := [], waiting := [] }),
      routeCounters := [], streams := [],
      workloads := i.workloads.map fun w => (w.id, { instants := 0, arrivals := 0, cursor := {} }) }
  -- each workload's initial entries, in input order
  let (c, n, _, drs) := i.workloads.foldl (fun (c, n, nid, drs) w =>
    match c.workloads.find? (·.1 == w.id) with
    | some (_, st) =>
      let (c, st, n, nid, ds) := initialWorkload i c w st n nid
      ({ c with workloads := setW c.workloads w.id st }, n, nid, drs ++ ds)
    | none => (c, n, nid, drs)) (c, n, 0, [])
  (c, n, drs)

structure Trace2 where
  input : Input
  initialDraws : List Draw
  faults : List String
  initial : Conf
  steps : List Step2
  outcome : Outcome2
  final : Conf

/-- What a run starts from: the environment, the initial configuration, its draws and the first
configuration of the run. -/
structure Prep where
  env : Env
  initial : Conf
  initialDraws : List Draw
  c0 : Config
  bound : Nat

def runPrep (i : Input) : Prep :=
  let env := envOf i
  let (initial, seq, initialDraws) := initialConf i env.faults
  let (conf, nid) := initial.copy 1
  { env, initial, initialDraws, c0 := { conf, seq, nid, attempts := [], delayedBy := [], taken := 0 },
    bound := i.scenario.stepLimit }

/-- The run from `p`, its steps given to `push` from `k0`. -/
def runFrom (p : Prep) (push : σ → Step2 → σ) (k0 : σ) : RunS σ :=
  loop push p.env p.bound p.bound
    { config := p.c0, kept := k0, outcome := if p.c0.conf.pending.isEmpty then .quiescent else .running }

theorem runFrom_mapKept {σ τ : Type} (p : Prep) (push₁ : σ → Step2 → σ) (push₂ : τ → Step2 → τ) (f : σ → τ)
    (hf : ∀ k st, f (push₁ k st) = push₂ (f k) st) (k0 : σ) :
    runFrom p push₂ (f k0) = (runFrom p push₁ k0).mapKept f := by
  unfold runFrom
  rw [← loop_mapKept push₁ push₂ f hf]
  rfl

def traceOf (i : Input) : Trace2 :=
  let p := runPrep i
  let r := runFrom p (fun ks st => st :: ks) []
  { input := i, initialDraws := p.initialDraws, faults := p.env.faultIds, initial := p.initial,
    steps := r.kept.reverse, outcome := r.outcome, final := r.config.conf }

end Exegra.V2
