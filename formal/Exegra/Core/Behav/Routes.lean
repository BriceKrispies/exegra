import Exegra.Core.Behav.Links

/-! Routes of the behaviour calculus: deciding the instance a route sends to. -/

namespace Exegra.Core.Behav

/-! ### Routes (WG-5683)

When an event entry that has no target and whose routes are not decided yet is delivered, the
routes of its event are decided first, in `Sys.routes` order, before the faults act on the attempt
(format 2's `decideRoutes`, Format2.lean:1770-1830 and 2283-2291): each picks one instance of its
behaviour, a keyed route creating the instance in the group's next free slot, a round-robin route
advancing its counter, a random route taking one draw of the step (the first of its world draws).
The entry then carries the routes, and a delayed or duplicated copy keeps them. -/

/-- The units machine `m` holds plus its requests waiting, on resource state `s` (format 2's load
of an instance for a least-busy route). -/
def loadOf (m : Nat) (s : RSt) : Nat :=
  Res.sumUnits (fun h => h.owner == m) s.holds + (s.waiting.filter (·.owner == m)).length

/-- The first machine of least load (format 2 keeps the earlier one on a tie). -/
def leastOf (ld : Nat → Nat) : List Nat → Option Nat → Option Nat
  | [], acc => acc
  | m :: ms, none => leastOf ld ms (some m)
  | m :: ms, some u => leastOf ld ms (some (if ld m < ld u then m else u))

/-- What a route decision reads and writes: the machines (liveness and keys) and the counters; it
also reads the world. -/
abbrev RSt' := List MState × List Nat

/-- A route decision takes a draw: a random route whose behaviour has an instance. -/
def routeDraws (r : Route) (st : RSt') : Bool :=
  match r.by_ with
  | .random => !(instsOf st.1 r.group).isEmpty
  | _ => false

/-- The decision of route `i` for entry `e` from machines and counters `st` (reading the world
`w`) when it takes no draw: the machines and counters after it (a keyed instance created, a counter
advanced) and the machine picked (`none`: the behaviour has no instance). -/
def routeDet (i : Nat) (r : Route) (e : Entry) (w : World) (st : RSt') : Except Err (RSt' × Option Nat) :=
  let ms := st.1
  let cs := st.2
  let insts := instsOf ms r.group
  match r.by_ with
  | .keyed f =>
    match lookupField f e.payload with
    | none => .error (.routeField i)
    | some v =>
      match insts.find? (fun m => (ms[m]?.bind (·.key)) == some v) with
      | some m => .ok (st, some m)
      | none =>
        match r.group.findSome? (fun m => match ms[m]? with
            | some x => if x.live then none else some (m, x)
            | none => none) with
        | none => .error (.routeFull i)
        | some (m, x) => .ok ((ms.set m { x with live := true, key := some v }, cs), some m)
  | .key f h =>
    match lookupField f e.payload with
    | none => .error (.routeField i)
    | some v => .ok (st, insts[h v % insts.length]?)
  | .roundRobin =>
    match insts with
    | [] => .ok (st, none)
    | _ =>
      let n := cs.getD i 0
      .ok ((ms, setAt cs i ((n + 1) % insts.length)), insts[n % insts.length]?)
  | .leastBusy res =>
    let ld := fun m => match res.bind (fun ri => w.res[ri]?) with
      | some s => loadOf m s
      | none => 0
    .ok (st, leastOf ld insts none)
  | .random => .ok (st, none)

/-- The decision of route `i` for entry `e`, with the step's draws left `ds`: the machines and
counters after it, the machine picked and the draws left. A random route whose behaviour has
instances takes the next draw, the position of the instance; `none`: no draw left, or one past the
instances. -/
def routeOne (i : Nat) (r : Route) (e : Entry) (w : World) (st : RSt') (ds : List Nat) :
    Option (Except Err (RSt' × Option Nat × List Nat)) :=
  if routeDraws r st then
    match ds with
    | d :: rest =>
      if d < (instsOf st.1 r.group).length then some (.ok (st, (instsOf st.1 r.group)[d]?, rest)) else none
    | [] => none
  else some ((routeDet i r e w st).map (fun x => (x.1, x.2, ds)))

/-- The decisions of the routes `rs` (with their indices), in order, stopping at the first that
fails (with the draws left then). -/
def routesFrom (e : Entry) (w : World) : List (Nat × Route) → RSt' → List (List Nat × Nat) → List Nat →
    Option (Except (Err × List Nat) (RSt' × List (List Nat × Nat) × List Nat))
  | [], st, acc, ds => some (.ok (st, acc, ds))
  | (i, r) :: rest, st, acc, ds =>
    match routeOne i r e w st ds with
    | none => none
    | some (.error err) => some (.error (err, ds))
    | some (.ok (st', pick, ds')) => routesFrom e w rest st' (acc ++ (pick.map (fun m => (r.group, m))).toList) ds'

/-- The routes of event `ev`, with their indices, in order. -/
def Sys.routesOf (sys : Sys) (ev : Nat) : List (Nat × Route) :=
  ((List.range sys.routes.length).zip sys.routes).filter (fun p => p.2.event == ev)

/-- An entry whose routes are decided when it is delivered: an event entry with no target, its
routes not decided yet, and its event has routes. -/
def Sys.toRoute (sys : Sys) (e : Entry) : Bool :=
  e.kind == .event && e.routes.isNone && e.target.isNone && !(sys.routesOf e.event).isEmpty

/-- Deciding the routes of entry `e` delivered from `c` with world draws `ds`: the configuration
after the decisions, the entry with its routes, and the draws left; `c`, `e` and `ds` themselves
when no route is decided. -/
def routeOf (sys : Sys) (c : Cfg) (e : Entry) (ds : List Nat) :
    Option (Except (Err × List Nat) (Cfg × Entry × List Nat)) :=
  if sys.toRoute e then
    match routesFrom e c.world (sys.routesOf e.event) (c.machines, c.counters) [] ds with
    | none => none
    | some (.error x) => some (.error x)
    | some (.ok (st, rs, rest)) =>
      some (.ok ({ c with machines := st.1, counters := st.2 }, { e with routes := some rs }, rest))
  else some (.ok (c, e, ds))

/-- The draw site of random route `i` (a site no transition has, so that the run's book can name
its stream, format 2's `route:{event}:{behavior}`). -/
def routeSite (i : Nat) : Nat × Nat × Nat := (i, 0, 4294967296)

/-- The draws the decisions of routes `rs` take: one per random route whose behaviour has an
instance, each one of the instances' positions, up to the first decision that fails. -/
def routeHolesFrom (e : Entry) (w : World) : List (Nat × Route) → RSt' → List ((Nat × Nat × Nat) × Dist)
  | [], _ => []
  | (i, r) :: rest, st =>
    if routeDraws r st then
      (routeSite i, Dist.choice (List.range (instsOf st.1 r.group).length)) :: routeHolesFrom e w rest st
    else match routeDet i r e w st with
      | .ok (st', _) => routeHolesFrom e w rest st'
      | .error _ => []

/-- The draws deciding the routes of entry `e` delivered from `c` takes: the first draws of the
step's world draws. -/
def routeHoles (sys : Sys) (c : Cfg) (e : Entry) : List ((Nat × Nat × Nat) × Dist) :=
  if sys.toRoute e then routeHolesFrom e c.world (sys.routesOf e.event) (c.machines, c.counters) else []

/-- The number of draws deciding the routes of `e` from `c` takes. -/
def Sys.nR (sys : Sys) (c : Cfg) (e : Entry) : Nat := (routeHoles sys c e).length

/-- `c` with the entry `e` at index `k` taken, and the parts of it that pauses defer queued. -/
def Cfg.popP (c : Cfg) (act : List (Nat × Fault)) (n k : Nat) (e : Entry) : Cfg :=
  (c.pop k e).putAll (pauseCopies act c.machines n e)

/-- The delivery of an event entry `e` taken from index `k` of `c`, under the active faults `act`,
with phase 2 given by `p2` and world draws `wds`. The attempt count of its event is advanced; an
active `drop`/`lose` fault acting on the attempt drops it; otherwise the first active
`delay`/`retry` fault acting on it that has not delayed it yet re-queues it later; otherwise it is
delivered (phase 1 on the snapshot, phase 2, the commit, the settling of the world), and then a
`duplicate` fault may queue a copy. A step that does not settle takes no world draws. -/
def deliverEvent (sys : Sys)
    (p2 : Cfg → Entry → List (Winner sys) → List MState → Except Err (List MState × Emitted))
    (act : List (Nat × Fault)) (c : Cfg) (k : Nat) (e : Entry) (wds : List Nat) :
    Option (Except Err Cfg) :=
  let att := c.attemptsOf e.event + 1
  if act.any (fun p => p.2.hits [.drop, .lose] e.event att e.time) then
    if wds = [] then some (.ok (c.pop k e)) else none
  else match act.find? (fun p => p.2.hits [.delay, .retry] e.event att e.time && !(e.done.contains p.1)) with
    | some (i, f) =>
      if wds = [] then some (match later e i f.by_ with
        | .error err => .error err
        | .ok cp => .ok ((c.pop k e).enq cp)) else none
    | none => match winners sys act (c.popP act sys.sig.machines k e) e with
      | .error err => if wds = [] then some (.error err) else none
      | .ok ws => match p2 (c.popP act sys.sig.machines k e) e ws c.machines with
        | .error err => if wds = [] then some (.error err) else none
        | .ok (ms, bs) =>
          (settleFill sys ((c.popP act sys.sig.machines k e).commit sys.sig.machines ms bs) (inMachineOrder sys.sig.machines bs) wds).map
            (duplicate act e att)

/-- The delivery of the pending entry at index `k` under fault mask `mask`, with phase 2 given by
`p2` and world draws `wds` (format 2's `stepHead`, Format2.lean:2195-2330, in calculus terms). The
entry must have minimal time and not be after `stopAt`. An event entry is delivered by
`deliverEvent`; an entry of the world takes the world's step (`worldFill`). -/
def deliverWith (sys : Sys)
    (p2 : Cfg → Entry → List (Winner sys) → List MState → Except Err (List MState × Emitted))
    (mask : List Bool) (c : Cfg) (k : Nat) (wds : List Nat) : Option (Except Err Cfg) :=
  match c.pending[k]? with
  | none => none
  | some e =>
    if c.pending.all (fun x => decide (e.time ≤ x.time)) && sys.stopAt.all (fun s => decide (e.time ≤ s)) then
      match e.kind with
      | .event => match routeOf sys c e (wds.take (sys.nR c e)) with
        | none => none
        | some (.error (err, rest)) => if rest = [] ∧ wds.drop (sys.nR c e) = [] then some (.error err) else none
        | some (.ok (c1, e1, rest)) =>
          if rest = [] then deliverEvent sys p2 (sys.active mask) c1 k e1 (wds.drop (sys.nR c e)) else none
      | _ => worldFill sys c e wds
    else none

/-- Delivers the pending entry at index `k` under fault mask `mask`. `none`: no step has this
label (`k` is not the index of an entry of minimal time, or the entry is after `stopAt`).
`some (.error _)`: the step fails. Guards read the configuration at the start of the step, with
the time advanced to the entry's; the winners fire under snapshot reads (`phase2`). -/
def deliverAt (sys : Sys) (mask : List Bool) (c : Cfg) (k : Nat) (wds : List Nat) :
    Option (Except Err Cfg) :=
  deliverWith sys (phase2Fast sys) mask c k wds

/-- The delivery is `deliverWith` the phase 2 of snapshot reads (`phase2Fast_eq`). -/
theorem deliverAt_eq (sys : Sys) (mask : List Bool) (c : Cfg) (k : Nat) (wds : List Nat) :
    deliverAt sys mask c k wds = deliverWith sys (phase2 sys) mask c k wds := by
  unfold deliverAt; rw [phase2Fast_eq]

/-- For contrast, the same delivery under the next-configuration reads of `phase2Next`. -/
def deliverNext (sys : Sys) (mask : List Bool) (c : Cfg) (k : Nat) (wds : List Nat) :
    Option (Except Err Cfg) :=
  deliverWith sys (phase2Next sys) mask c k wds

/-- The state a delivery leads to from `c`: the new configuration, or the error state carrying
`c`. -/
def outcome (mask : List Bool) (c : Cfg) : Except Err Cfg → State
  | .ok c' => .run mask c'
  | .error _ => .err mask c

/-- Adds the entry of an `inject` fault to a queue; other faults add nothing. -/
def injectStep (q : List Entry) (p : Nat × Fault) : List Entry :=
  if p.2.kind = .inject then insertByTime q { time := p.2.at_, event := p.2.event, payload := p.2.payload }
  else q

/-- The entry of an edge of the window of resource fault `fi`. -/
def edgeEntry (fi t : Nat) (on : Bool) : Entry :=
  { time := t, event := 0, payload := [], kind := .faultEdge fi on }

/-- Adds the edges of a windowed resource fault on a resource of the system to a queue: the start
of its window, then its end if it has one; other faults add nothing. -/
def Sys.edgeStep (sys : Sys) (q : List Entry) (p : Nat × Fault) : List Entry :=
  if sys.edgeOk p.2 then
    match p.2.window with
    | some (a, some u) => insertByTime (insertByTime q (edgeEntry p.1 a true)) (edgeEntry p.1 u false)
    | some (a, none) => insertByTime q (edgeEntry p.1 a true)
    | none => q
  else if p.2.kind == .crash then insertByTime q (edgeEntry p.1 p.2.at_ true)
  else q

/-- An untimed resource fault on a resource of the system acts from the start; a `set-capacity`
among them sets the resource's capacity (the last one decides, format 2's `effCapacity faults []`,
Format2.lean:2414). Other faults leave the world as it is. -/
def Sys.initWorldStep (sys : Sys) (w : World) (p : Nat × Fault) : World :=
  if sys.edgeOk p.2 && p.2.window.isNone then
    let w := { w with active := w.active ++ [p.1] }
    if p.2.kind == .setCapacity then
      match w.res[p.2.res]? with
      | some s => { w with res := w.res.set p.2.res { s with capacity := p.2.capacity } }
      | none => w
    else w
  else w

/-- The initial configuration under `mask`: the scenario's entries, then the entries of the
active `inject` faults, then the edges of the active windowed resource faults, in fault order
(`initialConf`, Format2.lean:2374-2407); the untimed resource faults of the mask act from the
start. -/
def Sys.initCfg (sys : Sys) (mask : List Bool) : Cfg :=
  { sys.init with pending := (sys.active mask).foldl sys.edgeStep ((sys.active mask).foldl injectStep sys.init.pending),
                  world := (sys.active mask).foldl sys.initWorldStep sys.init.world }

@[simp] theorem resolve_active (sys : Sys) (ds : List Nat) (mask : List Bool) :
    (sys.resolve ds).active mask = sys.active mask := rfl
@[simp] theorem resolve_stopAt (sys : Sys) (ds : List Nat) : (sys.resolve ds).stopAt = sys.stopAt := rfl
@[simp] theorem resolve_sig (sys : Sys) (ds : List Nat) : (sys.resolve ds).sig = sys.sig := rfl
@[simp] theorem resolve_init (sys : Sys) (ds : List Nat) : (sys.resolve ds).init = sys.init := rfl
@[simp] theorem resolve_faults (sys : Sys) (ds : List Nat) : (sys.resolve ds).faults = sys.faults := rfl
theorem resolve_nil {sys : Sys} (h : sys.samples = []) (ds : List Nat) : sys.resolve ds = sys := by
  obtain ⟨sig, tr, init, fa, st, sa, rs⟩ := sys
  simp only at h
  subst h
  have key : ∀ (m : Fin sig.machines) (l : List (Exegra.Core.Behav.Trans sig m)),
      l.mapIdx (fun i t => { t with effects := t.effects.mapIdx (fun j (eff : Effect sig m) =>
          match (Sys.siteDraw { sig := sig, trans := tr, init := init, faults := fa, stopAt := st, samples := [], resources := rs } ds m.val i j) with
          | some a => eff.withAfter a
          | none => eff) }) = l := by
    intro m l
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_mapIdx, Sys.siteDraw, List.findIdx?_nil, Option.bind_none]
      cases l[i] with
      | mk a b c d e f =>
        simp only [Trans.mk.injEq, true_and, and_true]
        apply List.ext_getElem
        · simp
        · intro j _ _; simp
  simp only [Sys.resolve]
  congr 1
  funext m
  exact key m (tr m)

end Exegra.Core.Behav
