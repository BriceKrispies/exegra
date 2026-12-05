import Exegra.V2.Interp

/-!
Refusals: what a version-2 input may not contain or combine (`validate`), checked before either
path runs (`V2/Dispatch.lean`, `runInputLegacy`).
-/

namespace Exegra.V2

open Exegra.Res (ResourceDecl ClassDecl Req Hold RState)

/-! ## Refusals -/

def sampledSites (i : Input) : List String :=
  (i.behaviors.flatMap fun b => b.transitions.flatMap fun t =>
    (t.effects.zip (List.range t.effects.length)).filterMap fun (e, k) =>
      let site := s!"{b.id}:{t.id}:{k}"
      match e with
      | .emit _ d _ _ => if d.draws then some s!"after:{site}" else none
      | .sample _ d => if d.draws then some s!"sample:{site}" else none
      | .request _ _ _ _ d _ _ _ => if d.draws then some s!"demand:{site}" else none
      | .send _ (.dist d) _ _ _ _ => if d.draws then some s!"size:{site}" else none
      | .timer _ d _ _ => if d.draws then some s!"after:{site}" else none
      | _ => none) ++
  (i.links.filter (·.latency.draws)).map (fun l => s!"latency:{l.id}") ++
  (i.routes.filter (·.rby == "random")).map (fun r => s!"route:{r.event}:{r.behavior}") ++
  i.workloads.flatMap fun w =>
    (match w.groupSize with
     | some d => if d.draws then [s!"groups:{w.id}"] else []
     | none => []) ++
    (if w.kind != .open_ && w.start.draws then [s!"start:{w.id}"] else []) ++
    (if w.kind == .closed && w.think.draws then [s!"think:{w.id}"] else []) ++
    (if w.poisson then [s!"arrival:{w.id}"] else []) ++
    (if w.batch.draws then [s!"batch:{w.id}"] else []) ++
    (match w.clients with
     | some cl => if cl.roundRobin || w.kind != .open_ then [] else [s!"client:{w.id}"]
     | none => []) ++
    w.payload.filterMap fun (f, pf) => match pf with
      | .sample d => if d.draws then some s!"payload:{w.id}:{f}" else none
      | .choose .. => some s!"payload:{w.id}:{f}"
      | _ => none

def validate (i : Input) : Except String Unit := do
  let sid := i.scenario.id
  for b in i.behaviors do
    if (i.behavior? b.id).isNone then throw s!"Scenario \"{sid}\" lists \"{b.id}\", which is not a behavior."
  for id in dedup i.scenario.faults do
    if (i.fault? id).isNone then throw s!"\"{id}\" is not a fault in this model."
  let mut k := 0
  for st in i.scenario.steps do
    if !i.isEvent st.event then
      throw s!"Scenario \"{sid}\" step {k} delivers \"{st.event}\", which is not an event."
    k := k + 1
  for f in (envOf i).faults do
    if f.isKind "inject-event" then
      match f.event with
      | some e => if !i.isEvent e then throw s!"Fault \"{f.id}\" injects \"{e}\", which is not an event."
      | none => throw s!"Fault \"{f.id}\" injects \"undefined\", which is not an event."
  -- format 2: reserved names
  let ids := i.behaviors.map (·.id) ++ i.resources.map (·.id) ++ i.workloads.map (·.id) ++ i.links.map (·.id)
  for x in ids do
    if (ids.filter (· == x)).length > 1 then throw s!"Id \"{x}\" is reserved: it names more than one element."
  for b in i.behaviors do
    for v in b.variables do
      if v.name == "instance" then throw s!"Variable \"instance\" of \"{b.id}\" is reserved."
      match b.instances with
      | .single => pure ()
      | _ => if ["count", "sum", "min", "max", "instances"].contains v.name then
          throw s!"Variable \"{v.name}\" of \"{b.id}\" is reserved."
  -- unknown ids
  for r in i.routes do
    if !i.isEvent r.event then throw s!"Route names \"{r.event}\", which is not an event."
    match i.behavior? r.behavior with
    | none => throw s!"Route names \"{r.behavior}\", which is not a behavior."
    | some b =>
      match b.instances, r.rby with
      | .keyed .., "key" => pure ()
      | .keyed .., _ => throw s!"Route of \"{r.event}\" to keyed \"{b.id}\" must be by key."
      | _, _ => pure ()
    if r.rby == "key" && r.field.isNone then throw s!"Route of \"{r.event}\" to \"{r.behavior}\" needs a field."
    if r.rby == "least-busy" then
      match r.resource with
      | some x => if (i.resource? x).isNone then throw s!"Route names \"{x}\", which is not a resource."
      | none => throw s!"Route of \"{r.event}\" to \"{r.behavior}\" needs a resource."
  for b in i.behaviors do
    for t in b.transitions do
      for e in t.effects do
        match e with
        | .request _ res cls units _ thenEv refused _ =>
          match i.resource? res with
          | none => throw s!"Effect uses \"{res}\", which is not a resource."
          | some d =>
            match classIndex d cls with
            | none => throw s!"Effect names no class of \"{res}\"."
            | some c =>
              -- literal units only: computed units are refused at run time (reason `never`,
              -- `settleOne`) when they exceed what the class can ever grant
              if let .lit n := units then
                if d.neverGrants c n then
                  throw s!"Class \"{classId d c}\" of \"{res}\" can never grant {n} units."
          if !i.isEvent thenEv then throw s!"Effect emits \"{thenEv}\", which is not an event."
          if let some ev := refused then
            if !i.isEvent ev then throw s!"Effect emits \"{ev}\", which is not an event."
        | .release res cls _ =>
          match i.resource? res with
          | none => throw s!"Effect releases \"{res}\", which is not a resource."
          | some d => if (classIndex d cls).isNone then throw s!"Effect names no class of \"{res}\"."
        | .send _ _ _ _ via _ =>
          if !(i.links.any (·.id == via)) then throw s!"Effect sends over \"{via}\", which is not a link."
        | _ => pure ()
  for d in i.resources do
    let total := d.classes.foldl (fun acc c => acc + c.reserved) 0
    if total > d.capacity then throw s!"Resource \"{d.id}\" reserves more units than its capacity."
    for c in d.classes do
      if let some l := c.limit then
        if c.reserved > l then throw s!"Class \"{c.id}\" of \"{d.id}\" reserves more units than its limit."
  -- format-2 faults
  let sfaults := (envOf i).faults
  for f in sfaults do
    if f.isKind "inject-event" && f.window.isSome then throw s!"Fault \"{f.id}\": inject-event takes no window."
    if let some (a, some u) := f.window then
      if u ≤ a then throw s!"Fault \"{f.id}\" has an empty window."
    if f.isKind "crash-instance" then
      if (f.behavior.bind i.behavior?).isNone then
        throw s!"Fault \"{f.id}\" crashes \"{f.behavior.getD ""}\", which is not a behavior."
    if f.isKind "crash-node" then
      for (bid, _) in f.members do
        if (i.behavior? bid).isNone then
          throw s!"Fault \"{f.id}\" crashes \"{bid}\", which is not a behavior."
    if f.isKind "clock-skew" && (f.behavior.bind i.behavior?).isNone then
      throw s!"Fault \"{f.id}\" skews \"{f.behavior.getD ""}\", which is not a behavior."
    if f.isKind "pause-instance" && (f.behavior.bind i.behavior?).isNone then
      throw s!"Fault \"{f.id}\" pauses \"{f.behavior.getD ""}\", which is not a behavior."
    if f.isCrash then
      if let some ev := f.notify then
        if !i.isEvent ev then throw s!"Fault \"{f.id}\" notifies \"{ev}\", which is not an event."
    if f.isKind "replace-demand" then
      let ok := match f.behavior.bind i.behavior? with
        | some b => match (b.transitions.find? (some ·.id == f.transition)).bind (·.effects[f.effect]?) with
          | some (.request .use ..) => true
          | _ => false
        | none => false
      if !ok then throw s!"Fault \"{f.id}\" names no use effect."
    else if f.isResourceKind then
      match f.resource.bind i.resource? with
      | none => throw s!"Fault \"{f.id}\" names \"{f.resource.getD ""}\", which is not a resource."
      | some d =>
        if f.isKind "set-class-limit" && !(d.classes.any (some ·.id == f.cls)) then
          throw s!"Fault \"{f.id}\" names no class of \"{d.id}\"."
  -- validity after the fault mask (untimed faults)
  for d in i.resources do
    let cap := effCapacity sfaults [] d
    let total := d.classes.foldl (fun acc c => acc + c.reserved) 0
    if total > cap then
      let f := ((sfaults.filter fun f => f.window.isNone && f.isKind "set-capacity" && f.resource == some d.id).getLast?.map (·.id)).getD ""
      throw s!"Fault \"{f}\" leaves \"{d.id}\" with reserved units above capacity."
    let de := effDecl sfaults [] d
    for c in de.classes do
      if let some l := c.limit then
        if c.reserved > l then
          let f := ((sfaults.filter fun f => f.window.isNone && f.isKind "set-class-limit" && f.resource == some d.id && f.cls == some c.id).getLast?.map (·.id)).getD ""
          throw s!"Fault \"{f}\" leaves \"{d.id}\" with reserved units above a class limit."
  -- time
  if i.unit == "tick" && i.perSecond.isSome then throw "Unit tick has no rate."
  let mut li := 0
  for l in i.links do
    if i.perSecond.isNone && l.bandwidth.isSome then throw s!"Unit tick has no rate; \"links[{li}]\" needs one."
    li := li + 1
  -- workloads
  let mut wi := 0
  for w in i.workloads do
    if !i.isEvent w.event then throw s!"Workload \"{w.id}\" generates \"{w.event}\", which is not an event."
    if w.kind == .closed then
      if !i.isEvent w.reply then throw s!"Workload \"{w.id}\" waits for \"{w.reply}\", which is not an event."
      if let some to := w.timeout then
        if i.scenario.horizon.getD 0 + to ≥ two53 then
          throw s!"Workload \"{w.id}\" has a timeout that reaches 2^53 after the horizon."
    if w.kind == .population then
      match i.behavior? w.behavior with
      | some { instances := .keyed _ max, .. } =>
        let total := (i.workloads.filter fun x => x.kind == .population && x.behavior == w.behavior).foldl
          (fun acc x => acc + x.population) 0
        if total > max then throw s!"Population of \"{w.behavior}\" exceeds its max of {max} instances."
      | _ => throw s!"Workload \"{w.id}\" names \"{w.behavior}\", which is not a keyed behavior."
    if w.kind != .open_ then
      wi := wi + 1
      continue
    if i.perSecond.isNone then throw s!"Unit tick has no rate; \"workloads[{wi}]\" needs one."
    let ps := i.perSecond.getD 1
    let ok := (w.phases.all fun ph => decide (ph.start < ph.stop)) &&
      ((w.phases.zip w.phases.tail).all fun (a, b) => decide (a.stop ≤ b.start)) &&
      (match w.period with
       | some p => decide (p ≥ ((w.phases.getLast?).map (·.stop)).getD 0)
       | none => true) &&
      (w.poisson || w.phases.all fun ph => match ph.rate with
        | .ramp .. => false
        | _ => true)
    if !ok then throw s!"Workload \"{w.id}\" has malformed phases."
    let mut pi := 0
    for ph in w.phases do
      let ((a0, b0), (a1, b1)) := ph.rate.ends
      if ps * b0 < 100 * a0 || ps * b1 < 100 * a1 then
        throw s!"Phase {pi} of workload \"{w.id}\" has a mean interarrival below 100 base units; use a finer unit."
      pi := pi + 1
    if let .fixed 0 := w.batch then throw s!"Workload \"{w.id}\" has a batch below 1."
    if w.poisson && i.unitExp.isEmpty then
      throw "Input field \"unitExponential\" is required by a Poisson workload."
    wi := wi + 1
  -- seed
  if i.scenario.seed.isNone then
    if let some s := (sampledSites i).head? then throw s!"Input samples \"{s}\" but declares no seed."
  if !i.workloads.isEmpty && i.scenario.horizon.isNone then
    throw s!"Scenario \"{sid}\" has workloads but no horizon."
  for c in i.requests do
    if !i.isEvent c.startEvent then throw s!"Request class \"{c.id}\" starts on \"{c.startEvent}\", which is not an event."
    for (e, _) in c.ends do
      if !i.isEvent e then throw s!"Request class \"{c.id}\" ends on \"{e}\", which is not an event."
    if let some w := c.startWorkload then
      if !(i.workloads.any (·.id == w)) then throw s!"Request class \"{c.id}\" names \"{w}\", which is not a workload."
  if i.measures && i.scenario.horizon.isNone then
    throw s!"Scenario \"{sid}\" measures outputs but has no horizon."
  match i.scenario.horizon, i.scenario.warmup, i.scenario.stopAt with
  | some h, some w, _ => if w ≥ h then throw "Scenario warmup must be below its horizon."
  | _, _, _ => pure ()
  match i.scenario.horizon, i.scenario.stopAt with
  | some h, some s => if s < h then throw "Scenario stopAt must be at least its horizon."
  | _, _ => pure ()
  match i.series, i.scenario.horizon with
  | some b, some h =>
    if (h - i.scenario.warmup.getD 0) % b != 0 then throw "Metrics series bucket must divide the window."
  | _, _ => pure ()
  let mut xi := 0
  for (lo, hi) in i.windows do
    if lo ≥ hi then throw s!"Metrics window {xi} is empty."
    if let some h := i.scenario.horizon then
      if hi > h then throw s!"Metrics window {xi} ends after the horizon."
    xi := xi + 1

end Exegra.V2
