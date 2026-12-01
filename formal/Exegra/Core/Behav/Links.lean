import Exegra.Core.Behav.Settle

/-! Links of the behaviour calculus, and how the world step reduces without resources and links. -/

namespace Exegra.Core.Behav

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

end Exegra.Core.Behav
