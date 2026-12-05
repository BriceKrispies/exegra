import Exegra.V2.Conf

/-!
The legacy interpreter's phase 1 (choosing transitions) and phase 2 (effects, `runEffects`), links
and timers (`delayOf`), resource faults (`effDecl`, `effScale`) and settling (`settle`, `settleOne`,
`applyGrants`). The calculus path reuses `settle`, `settleOne` and `applyGrants` (`V2/B/Settle.lean`),
`runEffects` and `delayOf` (`V2/B/Step.lean`).
-/

namespace Exegra.V2

open Exegra.Res (ResourceDecl ClassDecl Req Hold RState)

/-! ## Phase 1 -/

def targeting (faults : List FaultIn) (kind tid : String) (time : Nat) : List FaultIn :=
  faults.filter fun f => f.isKind kind && f.transition == some tid && f.actsAt time

/-- Scan one instance's transitions (as `Exegra.scan`). -/
def scan (env : Env) (cur : Conf) (mk : String) (inst : Value) (state : Option String)
    (event : String) (payload : Value) (time : Nat) :
    List TransitionIn → List String → Bool → Bool → List FaultRecord →
    Except String (Option (TransitionIn × List FaultIn) × List String × Bool × Bool × List FaultRecord)
  | [], considered, dis, gf, recs => .ok (none, considered, dis, gf, recs)
  | t :: ts, considered, dis, gf, recs =>
    if some t.source != state || t.on != event then
      scan env cur mk inst state event payload time ts considered dis gf recs
    else
      let enablers := targeting env.faults "enable-transition" t.id time
      if t.faultOnly && enablers.isEmpty then
        scan env cur mk inst state event payload time ts considered dis gf recs
      else
        let considered := considered ++ [t.id]
        let disablers := targeting env.faults "disable-transition" t.id time
        match guardHolds env t cur mk inst payload time with
        | .error e => .error e
        | .ok false => scan env cur mk inst state event payload time ts considered dis true recs
        | .ok true =>
          if !disablers.isEmpty then
            scan env cur mk inst state event payload time ts considered true gf
              (recs ++ disablers.map fun d => { fault := d.id, effect := .disabled })
          else
            .ok (some (t, if t.faultOnly then enablers else []), considered, dis, gf, recs)

/-- A winner of phase 1: behavior, instance, machine key, transition. -/
structure Winner where
  b : BehaviorIn
  inst : Value
  key : String
  t : TransitionIn

def chooseInst (env : Env) (cur : Conf) (b : BehaviorIn) (inst : Value) (event : String)
    (payload : Value) (time : Nat) :
    Except String (Option Winner × Option Ignored2 × List FaultRecord) :=
  let mk := machineKey b inst
  let state := (cur.machine? mk).map (·.state)
  match scan env cur mk inst state event payload time b.transitions [] false false [] with
  | .error e => .error e
  | .ok (some (t, enablers), _, _, _, recs) =>
    .ok (some { b, inst, key := mk, t }, none, recs ++ enablers.map fun e => { fault := e.id, effect := .enabled })
  | .ok (none, considered, dis, gf, recs) =>
    let reason := if dis then IgnoredReason.disabled else if gf then .guardFalse else .noTransition
    .ok (none, some { base := { behavior := b.id, reason, considered }, inst := some inst }, recs)

/-- How an entry addresses a behavior: not at all, these instances, or an instance it cannot reach
(down or of an earlier incarnation) or no instance at all (every one is down). A targeted entry to a down
or stale instance never gets here: it is a drop step. -/
inductive Addressed where
  | none
  | insts (vs : List Value)
  | unreachable (reason : IgnoredReason) (inst : Option Value)

/-- The instances of `b` an entry addresses (`crash-instance`: a broadcast skips down instances; a routed
instance that is down or was routed at another incarnation is unreachable). -/
def addressed (cur : Conf) (head : Entry) (b : BehaviorIn) : Addressed :=
  match head.target with
  | some a => if a.behavior == b.id then
      .insts (if (cur.instsOf b.id).any (fun v => Json.write v == Json.write a.inst) then [a.inst] else []) else .none
  | none =>
    match head.routes.bind fun rs => rs.find? (·.1 == b.id) with
    | some (_, v) =>
      let mk := machineKey b v
      if cur.isDown mk then .unreachable .crashed (some v)
      else if (head.routeIncs.find? (·.1 == b.id)).any (·.2 != cur.incOf mk) then .unreachable .stale (some v)
      else .insts [v]
    | none =>
      let all := cur.instsOf b.id
      let up := all.filter fun v => !cur.isDown (machineKey b v)
      if !all.isEmpty && up.isEmpty then .unreachable .noInstance none else .insts up

/-- The first `pause-instance` fault (in `faults` order) pausing instance `inst` of `b` at `time`. -/
def pauseOf (env : Env) (time : Nat) (b : BehaviorIn) (inst : Value) : Option FaultIn :=
  env.faults.find? fun f => f.isKind "pause-instance" && f.behavior == some b.id &&
    Json.write f.inst == Json.write inst && f.actsAt time

/-- The pause's end: the `until` of its window. -/
def pauseEnd (f : FaultIn) : Nat := ((f.window.bind (·.2))).getD 0

def chooseAll (env : Env) (cur : Conf) (head : Entry) (skip : List String := []) :
    List BehaviorIn → Except String (List Winner × List Ignored2 × List FaultRecord)
  | [] => .ok ([], [], [])
  | b :: bs => do
    let addr := match addressed cur head b with
      -- the paused recipients get a deferred copy instead; none left means nothing to record
      | .insts vs =>
        let up := vs.filter fun v => !skip.contains (machineKey b v)
        if !vs.isEmpty && up.isEmpty then Addressed.none else .insts up
      | a => a
    let (ws, igs, recs) ← match addr with
      | .none => pure ([], [], [])
      | .unreachable reason iv => pure ([], [({ base := { behavior := b.id, reason := reason, considered := [] }, inst := iv } : Ignored2)], [])
      | .insts [] => pure ([], [({ base := { behavior := b.id, reason := .noTransition, considered := [] }, inst := none } : Ignored2)], [])
      | .insts insts => insts.foldlM (fun (ws, igs, recs) inst => do
          let (w, ig, r) ← chooseInst env cur b inst head.event head.payload head.time
          pure (ws ++ w.toList, igs ++ ig.toList, recs ++ r)) ([], [], [])
    let (ws', igs', recs') ← chooseAll env cur head skip bs
    pure (ws ++ ws', igs ++ igs', recs ++ recs')

/-! ## Phase 2 -/

/-- A resource operation recorded in phase 2. -/
inductive Op where
  | req (r : Req String ReqInfo) (maxWait : Option Nat)
  | release (owner : String) (cls : Nat) (units : Nat)
  deriving Inhabited

structure FireState where
  next : Conf
  seq : Nat
  nid : Nat
  draws : List Draw
  ops : List (String × Op)
  lrecs : List LinkRec := []

def two53 : Nat := 9007199254740992

def evalEntries (env : Env) (view start : Conf) (mk : String) (inst payload : Value) (time : Nat) :
    List (String × Value) → List (String × Value) → Nat → Except String (List (String × Value) × Nat)
  | [], acc, nid => .ok (acc, nid)
  | (k, v) :: rest, acc, nid =>
    match valueOf env (some v) view start mk inst payload time nid with
    | .error e => .error e
    | .ok (x, nid) => evalEntries env view start mk inst payload time rest (objInsert acc k x) nid

/-! ## Links and timers -/

/-- Remove every queued entry with timer id `tid`. -/
def dropTimer (q : List Entry) (tid : String) : List Entry := q.filter (·.timer != some tid)

def linkRec (l k : String) (m : Msg) (action : String) (now : Nat) : LinkRec :=
  { link := l, queue := k, message := m.id, action, atTime := now, size := m.size }

/-- Propagation of message `m` at `now`: a latency drawn from `latency:<link>`, and the delivery
entry at `now + latency` (on an ordered link, no earlier than the previous delivery of that
queue). -/
def propagate (i : Input) (l : LinkIn) (k : String) (m : Msg) (now : Nat) (s : FireState) :
    Except String FireState :=
  let (lat, drs, streams) := sample i.scenario.seed s.next.streams s!"latency:{l.id}" l.latency
  let q := s.next.lqueue l.id k
  let t := if l.ordered then max (now + lat) (q.lastDelivery.getD 0) else now + lat
  if t ≥ two53 then .error "Value time exceeds 2^53." else
  let e : Entry :=
    { seq := s.seq, time := t, scheduledAt := t, event := m.event, payload := m.payload,
      source := .link l.id m.id, kind := .event, target := m.target, sender := m.sender, routes := none }
  let next := { s.next with streams, pending := insertE s.next.pending e }
  let next := if l.ordered then next.setLQueue l.id k { q with lastDelivery := some t } else next
  .ok { s with next, seq := s.seq + 1, draws := s.draws ++ drs,
               lrecs := s.lrecs ++ [linkRec l.id k m "propagated" now] }

/-- Message `m` starts its transfer at `now`: its `link-done` entry at `now + ⌈size·perSecond/bandwidth⌉`. -/
def startTransfer (i : Input) (l : LinkIn) (k : String) (m : Msg) (now : Nat) (s : FireState) :
    Except String FireState :=
  let bw := l.bandwidth.getD 1
  let tt := (m.size * i.perSecond.getD 1 + bw - 1) / bw
  if now + tt ≥ two53 then .error "Value time exceeds 2^53." else
  let e : Entry :=
    { seq := s.seq, time := now + tt, scheduledAt := now + tt, event := "", payload := .null,
      source := .link l.id m.id, kind := .linkDone l.id k m.id, target := none, sender := none, routes := none }
  let q := s.next.lqueue l.id k
  let next := ({ s.next with pending := insertE s.next.pending e }).setLQueue l.id k { q with inTransfer := some m }
  .ok { s with next, seq := s.seq + 1, lrecs := s.lrecs ++ [linkRec l.id k m "started" now] }

/-- Send message `m` on queue `k` of link `l` at `now`. Without bandwidth, and for a message of
size 0 on a link that is not ordered, straight to propagation; otherwise it starts its transfer
when the queue is idle, or waits. Beyond `queueBound` the newest waiting message is lost, or
with fan-out the oldest. -/
def sendMsg (i : Input) (l : LinkIn) (fan : Bool) (k : String) (m : Msg) (now : Nat) (s : FireState) :
    Except String FireState :=
  if l.bandwidth.isNone || (!l.ordered && m.size == 0) then propagate i l k m now s else
  let q := s.next.lqueue l.id k
  if q.inTransfer.isNone then startTransfer i l k m now s else
  let ws := q.waiting ++ [m]
  let (ws, lost) : List Msg × Option Msg := match l.queueBound with
    | some b => if ws.length > b then (if fan then (ws.drop 1, ws.head?) else (ws.dropLast, ws.getLast?)) else (ws, none)
    | none => (ws, none)
  let recs := [linkRec l.id k m "queued" now] ++ (lost.map fun x => linkRec l.id k x "lost" now).toList
  .ok { s with next := s.next.setLQueue l.id k { q with waiting := ws }, lrecs := s.lrecs ++ recs }

/-- The receivers of a fan-out over link `l`: every instance of every behavior whose subject is
the link's `to`, in behavior order and index (creation) order. -/
def fanReceivers (i : Input) (c : Conf) (l : LinkIn) : List (String × Option Addr) :=
  i.behaviors.flatMap fun b =>
    if b.subject == some l.target then
      (c.instsOf b.id).map fun v => (machineKey b v, some { behavior := b.id, inst := v, incarnation := c.incOf (machineKey b v) })
    else []

/-- The size of a message: an integer in `[0, 2^40)`. -/
def sizeOf (event : String) (v : Value) : Except String Nat :=
  let err (x : String) := s!"Size of emit \"{event}\" must be an integer in [0, 2^40), got {x}."
  match v with
  | .num x =>
    if Num.isInteger x && x ≥ 0 && x < 1099511627776 then .ok x.floor.toNat else .error (err (Json.write v))
  | _ => .error (err v.typeName)

/-- A computed timer delay: the expression's value, a whole number of at least 0, times `scale`. -/
def delayOf (name : String) (v : Value) (scale : Nat) : Except String Nat :=
  let err (x : String) := s!"Delay of timer \"{name}\" must be a whole number of at least 0, got {x}."
  match v with
  | .num x =>
    if Num.isInteger x && x ≥ 0 then
      let d := x.floor.toNat * scale
      if d < two53 then .ok d else .error s!"Delay of timer \"{name}\" is 2^53 base units or more."
    else .error (err (Json.write v))
  | _ => .error (err v.typeName)

/-- Computed resource units (`docs/fidelity.md`, "Computed resource units"): the expression's
value, a whole number in `[1, 2^32)`. -/
def unitsVal (res : String) (v : Value) : Except String Nat :=
  let err (x : String) := s!"Effect units of \"{res}\" evaluated to {x}, not a whole number in [1, 2^32)."
  match v with
  | .num x =>
    if Num.isInteger x && x ≥ 1 && x < 4294967296 then .ok x.floor.toNat else .error (err (Json.write v))
  | _ => .error (err v.typeName)

/-- The units of a `use`, `acquire` or `release` of `res`: the literal, or the expression evaluated
in the effect's scope. -/
def unitsOf (env : Env) (res : String) (u : UnitsIn) (view start : Conf) (mk : String) (inst payload : Value)
    (time : Nat) : Except String Nat :=
  match u with
  | .lit n => .ok n
  | .expr src => do unitsVal res (← evalIn env src view start mk inst payload time)

def runEffects (env : Env) (start : Conf) (head : Entry) (w : Winner) :
    Nat → List Effect → FireState → List SetRecord → List EmitRecord →
    Except String (FireState × List SetRecord × List EmitRecord)
  | _, [], s, sets, emits => .ok (s, sets, emits)
  | k, e :: rest, s, sets, emits =>
    let site := s!"{w.b.id}:{w.t.id}:{k}"
    let time := head.time
    match e with
    | .set varName to =>
      match s.next.machine? w.key with
      | none => .error s!"Effect sets \"{varName}\", which is not a variable of \"{w.b.id}\"."
      | some m =>
        if !objHas m.vars varName then
          .error s!"Effect sets \"{varName}\", which is not a variable of \"{w.b.id}\"."
        else
          match valueOf env to s.next start w.key w.inst head.payload time s.nid with
          | .error e => .error e
          | .ok (value, nid) =>
            let before := (objGet? m.vars varName).getD .undef
            let next := s.next.setMachine w.key { m with vars := objSet m.vars varName value }
            runEffects env start head w (k + 1) rest { s with next, nid }
              (sets ++ [{ varName, before, after := value }]) emits
    | .sample varName d =>
      match s.next.machine? w.key with
      | none => .error s!"Effect sets \"{varName}\", which is not a variable of \"{w.b.id}\"."
      | some m =>
        if !objHas m.vars varName then
          .error s!"Effect sets \"{varName}\", which is not a variable of \"{w.b.id}\"."
        else
          let (x, drs, streams) := sample env.input.scenario.seed s.next.streams s!"sample:{site}" d
          let value := Value.num (↑x : Rat)
          let before := (objGet? m.vars varName).getD .undef
          let next := { s.next.setMachine w.key { m with vars := objSet m.vars varName value } with streams }
          runEffects env start head w (k + 1) rest { s with next, draws := s.draws ++ drs }
            (sets ++ [{ varName, before, after := value }]) emits
    | .emit event after entries reply =>
      if !env.input.isEvent event then .error s!"Effect emits \"{event}\", which is not an event."
      else
        let (delay, drs, streams) := sample env.input.scenario.seed s.next.streams s!"after:{site}" after
        let atTime := s.next.time + delay
        if atTime ≥ two53 then .error "Value time exceeds 2^53." else
        match evalEntries env s.next start w.key w.inst head.payload time entries [] s.nid with
        | .error e => .error e
        | .ok (fs, nid) =>
          match (if reply then
              match head.sender with
              | some a => .ok (some a)
              | none => .error s!"Effect replies to \"{head.event}\", which has no requester."
            else .ok none : Except String (Option Addr)) with
          | .error e => .error e
          | .ok target =>
          let pv : Value := .obj nid fs
          let entry : Entry :=
            { seq := s.seq, time := atTime, scheduledAt := atTime, event, payload := pv,
              source := .transition w.t.id w.b.id, kind := .event, target,
              sender := some { behavior := w.b.id, inst := w.inst, incarnation := s.next.incOf w.key }, routes := none }
          let next := { s.next with pending := insertE s.next.pending entry, streams }
          runEffects env start head w (k + 1) rest
            { s with next, seq := s.seq + 1, nid := nid + 1, draws := s.draws ++ drs } sets
            (emits ++ [{ event, time := (↑atTime : Rat), seq := s.seq, payload := pv }])
    | .request kind res cls units demand thenEv refused entries =>
      match env.input.resource? res with
      | none => .error s!"Effect uses \"{res}\", which is not a resource."
      | some d =>
        match classIndex d cls with
        | none => .error s!"Effect names no class of \"{res}\"."
        | some ci =>
          -- ORDER: the units (a computed count evaluated) come before the payload.
          match unitsOf env res units s.next start w.key w.inst head.payload time with
          | .error e => .error e
          | .ok units =>
          match evalEntries env s.next start w.key w.inst head.payload time entries [] s.nid with
          | .error e => .error e
          | .ok (fs, nid) =>
            let info : ReqInfo :=
              { requester := { behavior := w.b.id, inst := w.inst, incarnation := s.next.incOf w.key },
                requesterKey := w.key, thenEv, refused, payload := fs, demand,
                stream := s!"demand:{site}" }
            let r : Req String ReqInfo :=
              { id := 0, owner := w.key, cls := ci, units, since := time, kind, info }
            runEffects env start head w (k + 1) rest
              { s with nid, ops := s.ops ++ [(res, .req r ((d.classAt? ci).bind (·.maxWait)))] } sets emits
    | .release res cls units =>
      match env.input.resource? res with
      | none => .error s!"Effect releases \"{res}\", which is not a resource."
      | some d =>
        match classIndex d cls with
        | none => .error s!"Effect names no class of \"{res}\"."
        | some ci =>
          match unitsOf env res units s.next start w.key w.inst head.payload time with
          | .error e => .error e
          | .ok units =>
          runEffects env start head w (k + 1) rest
            { s with ops := s.ops ++ [(res, .release w.key ci units)] } sets emits
    | .send event size entries reply via fan =>
      if !env.input.isEvent event then .error s!"Effect emits \"{event}\", which is not an event." else
      match env.input.links.find? (·.id == via) with
      | none => .error s!"Effect sends over \"{via}\", which is not a link."
      | some l =>
        let fan := fan || l.fanout
        let sized : Except String (Nat × List Draw × List (String × Nat)) := match size with
          | .none => .ok (0, [], s.next.streams)
          | .dist d => .ok (sample env.input.scenario.seed s.next.streams s!"size:{site}" d)
          | .expr src => do
            let v ← evalIn env src s.next start w.key w.inst head.payload time
            pure (← sizeOf event v, [], s.next.streams)
        match sized with
        | .error e => .error e
        | .ok (sz, drs, streams) =>
        match evalEntries env s.next start w.key w.inst head.payload time entries [] s.nid with
        | .error e => .error e
        | .ok (fs, nid) =>
          match (if reply then
              match head.sender with
              | some a => .ok (some a)
              | none => .error s!"Effect replies to \"{head.event}\", which has no requester."
            else .ok none : Except String (Option Addr)) with
          | .error e => .error e
          | .ok target =>
          let receivers := if fan then fanReceivers env.input s.next l else [("", target)]
          let sender := some { behavior := w.b.id, inst := w.inst, incarnation := s.next.incOf w.key : Addr }
          let s := { s with next := { s.next with streams }, nid, draws := s.draws ++ drs }
          let r : Except String (FireState × List EmitRecord) := receivers.foldlM (fun (s, ems) (k, tg) =>
            let m : Msg := { id := s.seq, event, payload := .obj s.nid fs, size := sz, sentAt := time,
                             target := tg, sender }
            match sendMsg env.input l fan k m time { s with seq := s.seq + 1, nid := s.nid + 1 } with
            | .error e => .error e
            | .ok s => .ok (s, ems ++ [{ event, time := (↑time : Rat), seq := m.id, payload := m.payload }])) (s, [])
          match r with
          | .error e => .error e
          | .ok (s, ems) => runEffects env start head w (k + 1) rest s sets (emits ++ ems)
    | .timer name after event entries =>
      if !env.input.isEvent event then .error s!"Effect emits \"{event}\", which is not an event." else
      -- ORDER: the delay (drawn, or its expression evaluated) comes before the payload.
      let delayed : Except String (Nat × List Draw × List (String × Nat)) := match after with
        | .dist d => .ok (sample env.input.scenario.seed s.next.streams s!"after:{site}" d)
        | .expr src scale => do
          let v ← evalIn env src s.next start w.key w.inst head.payload time
          pure (← delayOf name v scale, [], s.next.streams)
      match delayed with
      | .error e => .error e
      | .ok (delay, drs, streams) =>
      -- a timer counts on the machine's clock: a skewed clock that runs fast fires it early
      let delay := timerDelay env w.key time delay
      let atTime := s.next.time + delay
      if atTime ≥ two53 then .error "Value time exceeds 2^53." else
      match evalEntries env s.next start w.key w.inst head.payload time entries [] s.nid with
      | .error e => .error e
      | .ok (fs, nid) =>
        let tid := s!"{w.key}/{name}"
        let pv : Value := .obj nid fs
        let entry : Entry :=
          { seq := s.seq, time := atTime, scheduledAt := atTime, event, payload := pv,
            source := .timer w.b.id w.inst name, kind := .event,
            target := some { behavior := w.b.id, inst := w.inst, incarnation := s.next.incOf w.key }, sender := none,
            routes := none, timer := some tid }
        let next := { s.next with pending := insertE (dropTimer s.next.pending tid) entry, streams }
        runEffects env start head w (k + 1) rest
          { s with next, seq := s.seq + 1, nid := nid + 1, draws := s.draws ++ drs } sets
          (emits ++ [{ event, time := (↑atTime : Rat), seq := s.seq, payload := pv }])
    | .cancel name =>
      let tid := s!"{w.key}/{name}"
      runEffects env start head w (k + 1) rest
        { s with next := { s.next with pending := dropTimer s.next.pending tid } } sets emits
    | .malformed => .error s!"Malformed effect in transition \"{w.t.id}\"."

def fireOne (env : Env) (start : Conf) (head : Entry) (w : Winner) (s : FireState) :
    Except String (Fired2 × FireState) := do
  let (s, sets, emitted) ← runEffects env start head w 0 w.t.effects s [] []
  let next := match s.next.machine? w.key with
    | some m => s.next.setMachine w.key { m with state := w.t.target }
    | none => s.next
  pure ({ base := { behavior := w.b.id, transition := w.t.id, source := w.t.source,
                    target := w.t.target, guard := w.t.guard, sets, emitted },
          inst := w.inst }, { s with next })

/-- Fire the winners of a step in order, by structural recursion: the definition `fireAll` is proved
equal to (`fireAll_eq_rec`). -/
def fireAllRec (env : Env) (start : Conf) (head : Entry) :
    List Winner → FireState → Except String (List Fired2 × FireState)
  | [], s => .ok ([], s)
  | w :: ws, s => do
    let (f, s) ← fireOne env start head w s
    let (fs, s) ← fireAllRec env start head ws s
    pure (f :: fs, s)

/-- `fireAll` with the firings so far, newest first: a tail call per winner, so a step that fires
thousands of instances does not grow the stack (claim `simultaneous-firings-bounded-stack`). -/
def fireAllGo (env : Env) (start : Conf) (head : Entry) :
    List Winner → FireState → List Fired2 → Except String (List Fired2 × FireState)
  | [], s, acc => .ok (acc.reverse, s)
  | w :: ws, s, acc =>
    match fireOne env start head w s with
    | .error e => .error e
    | .ok (f, s) => fireAllGo env start head ws s (f :: acc)

def fireAll (env : Env) (start : Conf) (head : Entry) (ws : List Winner) (s : FireState) :
    Except String (List Fired2 × FireState) :=
  fireAllGo env start head ws s []

theorem fireAllGo_eq (env : Env) (start : Conf) (head : Entry) :
    ∀ (ws : List Winner) (s : FireState) (acc : List Fired2),
      fireAllGo env start head ws s acc =
        (fireAllRec env start head ws s).map fun (fs, s) => (acc.reverse ++ fs, s)
  | [], s, acc => by simp [fireAllGo, fireAllRec, Except.map]
  | w :: ws, s, acc => by
    simp only [fireAllGo, fireAllRec]
    cases fireOne env start head w s with
    | error e => rfl
    | ok p =>
      obtain ⟨f, s'⟩ := p
      simp only [bind, Except.bind, pure, Except.pure]
      rw [fireAllGo_eq env start head ws s' (f :: acc)]
      cases fireAllRec env start head ws s' with
      | error e => rfl
      | ok q => simp [Except.map]

/-- **Firing with an accumulator is firing by recursion** (claim `fire-all-equals-recursive`). -/
theorem fireAll_eq_rec (env : Env) (start : Conf) (head : Entry) (ws : List Winner) (s : FireState) :
    fireAll env start head ws s = fireAllRec env start head ws s := by
  unfold fireAll
  rw [fireAllGo_eq]
  cases fireAllRec env start head ws s with
  | error e => rfl
  | ok q => simp [Except.map]

/-! ## Resource faults

The value in effect is a function of the faults acting on the target: the untimed ones, and the
windowed ones whose edge has started them (`Conf.active`). For `set-capacity`, `set-class-limit`
(per class) and `replace-demand` the last acting fault in `faults` order decides; `scale-demand`
factors multiply; `collapse-classes` collapses while any acts. -/

def activeFaults (faults : List FaultIn) (active : List String) : List FaultIn :=
  faults.filter fun f => f.window.isNone || active.contains f.id

def effCapacity (faults : List FaultIn) (active : List String) (d : ResourceDecl) : Nat :=
  (((activeFaults faults active).filter fun f => f.isKind "set-capacity" && f.resource == some d.id).getLast?.map
    (·.capacity)).getD d.capacity

/-- The resource as the acting faults leave it: class limits set, or collapsed into one strict
FIFO queue with no reservation, class limit or class bound. -/
def effDecl (faults : List FaultIn) (active : List String) (d : ResourceDecl) : ResourceDecl :=
  let act := activeFaults faults active
  let classes := d.classes.map fun cl =>
    match (act.filter fun f => f.isKind "set-class-limit" && f.resource == some d.id && f.cls == some cl.id).getLast? with
    | some f => { cl with limit := some f.limit }
    | none => cl
  if act.any (fun f => f.isKind "collapse-classes" && f.resource == some d.id) then
    { d with byPriority := false, strict := true,
             classes := classes.map fun cl => { cl with reserved := 0, limit := none, queueBound := none } }
  else { d with classes }

/-- The combined `scale-demand` factor of a resource, in lowest terms. -/
def effScale (faults : List FaultIn) (active : List String) (res : String) : Except String (Nat × Nat) :=
  let (n, m) := (activeFaults faults active).foldl (fun (n, m) f =>
    if f.isKind "scale-demand" && f.resource == some res then (n * f.num, m * f.den) else (n, m)) (1, 1)
  let g := Nat.gcd n m
  let (n, m) := (n / g, m / g)
  if n ≥ 4294967296 || m ≥ 4294967296 then .error s!"Value demand scale of \"{res}\" exceeds 2^32."
  else .ok (n, m)

/-- The demand a `use` draws from: the last acting `replace-demand` of its site, else its own. -/
def effDemand (faults : List FaultIn) (active : List String) (stream : String) (d : Dist) : Dist :=
  (((activeFaults faults active).filter fun f =>
      f.isKind "replace-demand" &&
      s!"demand:{f.behavior.getD ""}:{f.transition.getD ""}:{f.effect}" == stream).getLast?.map (·.demand)).getD d

/-! ## Settling -/

structure Settle where
  conf : Conf
  seq : Nat
  nid : Nat
  draws : List Draw
  recs : List ResRecord

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Delete the `wait-timeout` and `wake` entries of a request leaving the queue. -/
def removeTimeout (res : String) (rid : Nat) (q : List Entry) : List Entry :=
  q.filter fun e => match e.kind with
    | .waitTimeout r i => !(r == res && i == rid)
    | .wake r i => !(r == res && i == rid)
    | _ => true

def classId (d : ResourceDecl) (c : Nat) : String := ((d.classAt? c).map (·.id)).getD "default"

/-- The `then` or `refused` entry answering a request, targeted at its requester. -/
def answer (st : Settle) (res : String) (d : ResourceDecl) (r : Req String ReqInfo) (event : String)
    (outcome : String) (extra : List (String × Value)) : Settle :=
  -- ORDER: the effect's payload, then `resource`, `class` and the extra fields, each set as
  -- `o[k] = v` (a payload field of the same name is overwritten in place).
  let fs := ([("resource", Value.str res), ("class", .str (classId d r.cls))] ++ extra).foldl
    (fun acc (k, v) => objInsert acc k v) r.info.payload
  let (pv, nid) := (Value.obj st.nid fs, st.nid + 1)
  let e : Entry :=
    { seq := st.seq, time := st.conf.time, scheduledAt := st.conf.time, event, payload := pv,
      source := .resource res r.id outcome, kind := .event, target := some r.info.requester,
      sender := none, routes := none }
  { st with conf := { st.conf with pending := insertE st.conf.pending e }, seq := st.seq + 1, nid }

def resRec (res : String) (d : ResourceDecl) (r : Req String ReqInfo) (action : String) (atTime : Nat) : ResRecord :=
  { resource := res, cls := classId d r.cls, request := some r.id, action, atTime, waited := none,
    served := none, reason := none, units := none }

/-- Grant outcomes become entries and records, in grant order. -/
def applyGrants (env : Env) (res : String) (d : ResourceDecl) :
    List (Res.Out String ReqInfo) → Settle → Except String Settle
  | [], st => .ok st
  | .granted r occ :: rest, st =>
    let now := st.conf.time
    let waited := now - r.since
    let q := removeTimeout res r.id st.conf.pending
    let st := { st with conf := { st.conf with pending := q } }
    match r.kind with
    | .use =>
      match effScale env.faults st.conf.active res with
      | .error e => .error e
      | .ok (sn, sd) =>
      let demand := effDemand env.faults st.conf.active r.info.stream r.info.demand
      let (dd, drs, streams) := sample env.input.scenario.seed st.conf.streams r.info.stream demand
      let (num, den) := d.demandFactor.at occ
      let served := ceilDiv (dd * num * sn) (den * sd)
      if served ≥ two53 then .error s!"Value service time of \"{res}\" exceeds 2^53." else
      if now + served ≥ two53 then .error "Value time exceeds 2^53." else
      let e : Entry :=
        { seq := st.seq, time := now + served, scheduledAt := now + served, event := "",
          payload := .null, source := .resource res r.id "service-done",
          kind := .serviceDone res r waited served, target := none, sender := none, routes := none }
      applyGrants env res d rest
        { st with conf := { st.conf with pending := insertE st.conf.pending e, streams }, seq := st.seq + 1, draws := st.draws ++ drs, recs := st.recs ++ [{ resRec res d r "granted" now with waited := some waited }] }
    | .acquire =>
      let st := answer st res d r r.info.thenEv "granted" [("waited", .num (↑waited : Rat))]
      applyGrants env res d rest
        { st with recs := st.recs ++ [{ resRec res d r "granted" now with waited := some waited }] }
  | _ :: rest, st => applyGrants env res d rest st

/-- Requests removed at a bound, in removal order. -/
def applyRemoved (res : String) (d : ResourceDecl) : List (Req String ReqInfo) → Settle → Settle
  | [], st => st
  | r :: rest, st =>
    let now := st.conf.time
    let st := { st with conf := { st.conf with pending := removeTimeout res r.id st.conf.pending } }
    let waited := now - r.since
    let (action, reason) := match d.overflow with
      | .refuse => ("refused", some "bound")
      | .drop => ("dropped", none)
      | .shedOldest => ("shed", some "shed")
    let st := match reason, r.info.refused with
      | some why, some ev =>
        answer st res d r ev "refused" [("waited", .num (↑waited : Rat)), ("reason", .str why)]
      | _, _ => st
    applyRemoved res d rest
      { st with recs := st.recs ++ [{ resRec res d r action now with waited := some waited, reason }] }

/-- Settle one resource: releases, enqueues, grants, bounds. -/
def settleOne (env : Env) (res : String) (ops : List Op) (st : Settle) : Except String Settle := do
  let some d := env.input.resource? res | .ok st
  let some s := st.conf.resource? res | .ok st
  let now := st.conf.time
  -- 1. releases, in effect order
  let mut s := s
  let mut st := st
  for op in ops do
    if let .release owner c n := op then
      let held := Res.heldBy s.holds owner c
      if held < n then
        throw s!"Instance \"{owner}\" releases {n} units of \"{res}\" class \"{classId d c}\" but holds {held}."
      s := { s with holds := Res.consume owner c n s.holds }
      st := { st with recs := st.recs ++ [{ resource := res, cls := classId d c, request := none, action := "released", atTime := now, waited := none, served := none, reason := none, units := some n }] }
  -- 2. enqueues, in creation order
  let mut fresh : List Nat := []
  for op in ops do
    if let .req r maxWait := op then
      let r := { r with id := st.seq }
      st := { st with seq := st.seq + 1 }
      -- a request the class can never grant (computed units: literal ones are refused statically)
      -- is refused at once, reason `never`, without joining the queue
      if d.neverGrants r.cls r.units then
        st := match r.info.refused with
          | some ev => answer st res d r ev "refused" [("waited", .num 0), ("reason", .str "never")]
          | none => st
        st := { st with recs := st.recs ++ [{ resRec res d r "refused" now with waited := some 0, reason := some "never" }] }
        continue
      fresh := fresh ++ [r.id]
      s := { s with waiting := s.waiting ++ [r] }
      if let some mw := maxWait then
        if now + mw ≥ two53 then throw "Value time exceeds 2^53."
        let e : Entry :=
          { seq := st.seq, time := now + mw, scheduledAt := now + mw, event := "", payload := .null,
            source := .resource res r.id "wait-timeout", kind := .waitTimeout res r.id,
            target := none, sender := none, routes := none }
        st := { st with conf := { st.conf with pending := insertE st.conf.pending e }, seq := st.seq + 1 }
      st := { st with recs := st.recs ++ [resRec res d r "enqueued" now] }
  -- 3. grants, under the acting faults
  let de := effDecl env.faults st.conf.active d
  let s2 ← match env.input.wake? res with
    | none => do
      let (s2, outs) := Res.grantLoop de s.waiting.length s []
      st := { st with conf := st.conf.setResource res s2 }
      st ← applyGrants env res d outs st
      pure s2
    | some _ => do
      -- wake handoff: only this step's requests may take free units (barging)
      let (s2, outs) := Res.bargeLoop de fresh s
      st := { st with conf := st.conf.setResource res s2 }
      st ← applyGrants env res d outs st
      pure s2
  -- 4. bounds
  let (ws, removed) := Res.bounds de s2.waiting
  st := { st with conf := st.conf.setResource res { s2 with waiting := ws } }
  st := applyRemoved res d removed st
  -- 5. wake handoff, after the bounds so that no promise goes to a request a bound removes: free
  -- units wake the waiters the grant loop would serve, each after a drawn wake-up delay
  match env.input.wake? res with
  | none => pure st
  | some wd => do
    let mut s3 : RState String ReqInfo := { s2 with waiting := ws }
    for _ in List.range ws.length do
      match Res.nextToWake de s3 with
      | none => break
      | some r =>
        s3 := Res.markWaking s3 r.id
        let (dd, drs, streams) := sample env.input.scenario.seed st.conf.streams s!"wake:{res}" wd
        if now + dd ≥ two53 then throw "Value time exceeds 2^53."
        let e : Entry :=
          { seq := st.seq, time := now + dd, scheduledAt := now + dd, event := "", payload := .null,
            source := .resource res r.id "wake", kind := .wake res r.id,
            target := none, sender := none, routes := none }
        st := { st with conf := { st.conf with pending := insertE st.conf.pending e, streams },
                        seq := st.seq + 1, draws := st.draws ++ drs,
                        recs := st.recs ++ [resRec res d r "woken" now] }
    pure { st with conf := st.conf.setResource res s3 }

/-- Settle every resource the step touched, in input order. -/
def settle (env : Env) (ops : List (String × Op)) (touched : List String) (st : Settle) :
    Except String Settle :=
  env.input.resources.foldlM (fun st d =>
    if touched.contains d.id || ops.any (·.1 == d.id) then
      settleOne env d.id ((ops.filter (·.1 == d.id)).map (·.2)) st
    else .ok st) st

end Exegra.V2
