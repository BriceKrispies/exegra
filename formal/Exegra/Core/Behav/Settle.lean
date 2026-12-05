import Exegra.Core.Behav.Step

/-! Settling the world of resources after a step. -/

namespace Exegra.Core.Behav

/-! ### Settling the world (WG-5683)

After phase 2 the step's resource operations, in machine order and effect order, are applied to the
world: each resource that has an operation (or that the step otherwise touched) is settled, in
declaration order, as format 2's `settleOne` does (Format2.lean:1722-1766): releases, then
enqueues, then grants, then bounds. Settling is split in two. `settle` is a function of the world
alone and produces the new world and the list of its actions on the queue, in format 2's order: the
answers and wait-timeout entries it inserts, the wait-timeout entries it removes, the records it
reports, a failure, and for each granted `use` a *hole*: the service-done entry whose time needs a
draw of the request's demand. `fill` then performs the actions with the step's world draws, one per
hole in order. The holes are the step's **draw program**: a label's world draws must be one per
hole, each in the support of the hole's demand (`DrawsFit`). -/


/-- The operations of phase 2's output, tagged with the machine that produced them, in machine
order and, within a machine, in effect order. -/
def opsIn (outs : List Entry) : List (Nat × WOp) :=
  outs.filterMap fun x => match x.kind, x.sender with
    | .op o, some m => some (m, o)
    | _, _ => none

/-- The operations of phase 2's output in machine order. -/
def opsOf (n : Nat) (bs : Emitted) : List (Nat × WOp) := opsIn (inMachineOrder n bs)

/-- The resource an operation is on. -/
def WOp.res : WOp → Nat
  | .req r .. => r
  | .release r .. => r

/-- A record of settling, which the trace reports (format 2's resource records). -/
inductive Note where
  | released (res cls units : Nat)
  | enqueued (res : Nat) (r : RReq)
  | granted (res : Nat) (r : RReq) (waited : Nat)
  | removed (res : Nat) (r : RReq) (waited : Nat)
  | completed (res : Nat) (r : RReq) (waited served : Nat)
  | timedOut (res : Nat) (r : RReq) (waited : Nat)
  /-- Request `r` refused when it was made, reason `never`: its class can never grant its units
  (`Res.ResourceDecl.neverGrants`; computed units, `docs/fidelity.md`). -/
  | never (res : Nat) (r : RReq)
  /-- Link records (format 2's `LinkRec`): message `m` queued on queue `(l, k)`, lost from it,
  starting its transfer, or done with its transfer (its propagation is the `prop` action). -/
  | lqueued (l : Nat) (k : Option Nat) (m : Msg)
  | llost (l : Nat) (k : Option Nat) (m : Msg) (oldest : Bool)
  | lstarted (l : Nat) (k : Option Nat) (m : Msg)
  | ltransferred (l : Nat) (k : Option Nat) (m : Msg)

/-- An action of settling on the queue. `ins res rid outcome e` inserts the answer or wait-timeout
entry `e` of request `rid` (`outcome` is format 2's source outcome); `hole` inserts the service-done
entry of `use` request `r`, after a service time drawn from `demand` (its own, or the one a
`replace-demand` fault puts in its place) and scaled by `num/den`; `rm` removes request `rid`'s
wait-timeout entry; `note` reports; `fail` ends the step. -/
inductive Act where
  | ins (res rid : Nat) (outcome : String) (e : Entry)
  | hole (res : Nat) (r : RReq) (demand : Dist) (waited num den : Nat)
  | rm (res rid : Nat)
  | note (n : Note)
  | fail (err : Err)
  /-- Insert entry `e`: an entry phase 2 emitted, or a link's `link-done` entry. -/
  | put (e : Entry)
  /-- Propagate message `m` of queue `(l, k)` (format 2's `propagate`, Format2.lean:1364-1379): its
  delivery after a latency drawn from `lat` (a hole), on an `ordered` link no earlier than the
  queue's last delivery, which it then becomes. -/
  | prop (l : Nat) (k : Option Nat) (ordered : Bool) (lat : Dist) (m : Msg)
  /-- An operation on an instance (crash or restart). -/
  | inst (o : IOp)

/-- The draw site of the latency of link `l` (a site no transition has, so that the run's book can
name its stream, format 2's `latency:{link}`). -/
def linkSite (l : Nat) : Nat × Nat × Nat := (l, 1, 4294967296)

/-- The draws a list of actions needs: the demand of each hole, with its draw site (owner,
transition, effect), and the latency of each propagation, in order, up to the first failure (the
step ends there). -/
def holesOf : List Act → List ((Nat × Nat × Nat) × Dist)
  | [] => []
  | .hole _ r d _ _ _ :: as => ((r.owner, r.info.site.1, r.info.site.2), d) :: holesOf as
  | .prop l _ _ d _ :: as => (linkSite l, d) :: holesOf as
  | .fail _ :: _ => []
  | _ :: as => holesOf as

/-- The values a world draw of `d` may take: its support, or `0` for a distribution that has none
(format 2 draws `0` from an empty choice, Format2.lean:1130-1144). -/
def Dist.drawSupport (d : Dist) : List Nat :=
  match d.support with
  | [] => [0]
  | s => s

/-- The world draws fit the draw program: one per hole, each a value its demand may take. -/
def DrawsFit (ds : List Nat) (hs : List ((Nat × Nat × Nat) × Dist)) : Prop :=
  ds.length = hs.length ∧ ∀ p ∈ ds.zip hs, p.1 ∈ p.2.2.drawSupport

/-- Whether `v` is a value a world draw of `d` may take, decided without building the support:
`v ∈ d.drawSupport` decided by list membership built a million-element list for `uniform 0 1000000`
on every settle (docs/fidelity-worked-example.md: 40 MB of one run's heap). `Dist.drawMem_iff`
proves the two agree. -/
def Dist.drawMem (d : Dist) (v : Nat) : Bool :=
  match d with
  | .fixed w => v == w
  | .choice vs => if vs.isEmpty then v == 0 else vs.contains v
  | .uniform lo hi => if lo ≤ hi then decide (lo ≤ v ∧ v ≤ hi) else v == 0
  | .table pts =>
    match pts.map Prod.snd with
    | [] => v == 0
    | x :: xs =>
      if xs.foldl min x ≤ xs.foldl max x then decide (xs.foldl min x ≤ v ∧ v ≤ xs.foldl max x)
      else v == 0

private theorem range'_mem_or_zero (a b v : Nat) :
    (if a ≤ b then decide (a ≤ v ∧ v ≤ b) else v == 0) = true ↔
      v ∈ (match List.range' a (b + 1 - a) with | [] => [0] | s => s) := by
  split
  · rename_i h
    obtain ⟨n, hn⟩ : ∃ n, b + 1 - a = n + 1 := ⟨b - a, by omega⟩
    rw [hn, List.range'_succ]
    simp only [decide_eq_true_eq, List.mem_cons, List.mem_range'_1]
    omega
  · rename_i h
    have : b + 1 - a = 0 := by omega
    rw [this]
    simp

theorem Dist.drawMem_iff (d : Dist) (v : Nat) : d.drawMem v = true ↔ v ∈ d.drawSupport := by
  cases d with
  | fixed w => simp [Dist.drawMem, Dist.drawSupport, Dist.support]
  | choice vs =>
    cases vs with
    | nil => simp [Dist.drawMem, Dist.drawSupport, Dist.support]
    | cons x xs => simp [Dist.drawMem, Dist.drawSupport, Dist.support]
  | uniform lo hi =>
    simp only [Dist.drawMem, Dist.drawSupport, Dist.support]
    exact range'_mem_or_zero lo hi v
  | table pts =>
    simp only [Dist.drawMem, Dist.drawSupport, Dist.support]
    split
    · rename_i h; simp [h]
    · rename_i x xs h
      simp only [h]
      exact range'_mem_or_zero _ _ v

instance (ds : List Nat) (hs : List ((Nat × Nat × Nat) × Dist)) : Decidable (DrawsFit ds hs) :=
  decidable_of_iff (ds.length = hs.length ∧ ∀ p ∈ ds.zip hs, p.2.2.drawMem p.1 = true)
    (by simp only [DrawsFit, Dist.drawMem_iff])

/-- The identifier of a payload field name (`Exegra.V2.Elab.strId`). -/
def nameId (s : String) : Nat := s.foldl (fun acc c => acc * 1114113 + c.toNat + 1) 0

/-- `fs` with field `k` set to `v`: in place when present, else appended (format 2's `objInsert`). -/
def objIns (fs : List (Nat × Val)) (k : Nat) (v : Val) : List (Nat × Val) :=
  if fs.any (·.1 == k) then fs.map (fun p => if p.1 == k then (k, v) else p) else fs ++ [(k, v)]

/-- The id of class `c` of a resource (`"default"` when it has none). -/
def classId (d : Res.ResourceDecl) (c : Nat) : String := ((d.classAt? c).map (·.id)).getD "default"

/-- The entry answering request `r` with event `ev` at `now`, targeted at its owner: its payload,
then `resource`, `class` and the `extra` fields (format 2's `answer`, Format2.lean:1654-1665). -/
def answerEntry (now : Nat) (d : Res.ResourceDecl) (r : RReq) (ev : Nat)
    (extra : List (String × Val)) : Entry :=
  { time := now, event := ev, target := some r.owner,
    payload := ([("resource", Val.str d.id), ("class", .str (classId d r.cls))] ++ extra).foldl
      (fun acc (k, v) => objIns acc (nameId k) v) r.info.payload }

/-- The releases of a resource, in effect order: a release of more units than the owner holds of
the class fails the step. The flag says whether settling stops. -/
def releasesOf (ri : Nat) : List (Nat × Nat × Nat) → RSt → List Act → RSt × List Act × Bool
  | [], s, acts => (s, acts, false)
  | (m, c, n) :: rest, s, acts =>
    let held := Res.heldBy s.holds m c
    if held < n then (s, acts ++ [.fail (.release ri m c n held)], true)
    else releasesOf ri rest { s with holds := Res.consume m c n s.holds } (acts ++ [.note (.released ri c n)])

/-- The answer of a request refused when it was made, reason `never`, if it has a `refused` event. -/
def neverActs (now ri : Nat) (d : Res.ResourceDecl) (r : RReq) : List Act :=
  match r.info.refused with
  | some ev => [.ins ri r.id "refused" (answerEntry now d r ev [("waited", .int 0), ("reason", .str "never")])]
  | none => []

/-- The enqueues of a resource, in effect order: each request gets the next id, joins the waiting
list at `now`, and gets a wait-timeout entry when its class has a `maxWait`. A request its class
can never grant (`neverGrants` of the declared resource: computed units, since literal ones are
refused statically) is refused instead, reason `never`, and does not join the list. -/
def enqueuesOf (now ri : Nat) (d : Res.ResourceDecl) :
    List (Nat × Nat × Nat × Res.ReqKind × RInfo) → RSt → Nat → List Act → RSt × Nat × List Act × Bool
  | [], s, k, acts => (s, k, acts, false)
  | (m, c, n, kind, info) :: rest, s, k, acts =>
    let r : RReq := { id := k, owner := m, cls := c, units := n, since := now, kind, info }
    if d.neverGrants c n then
      enqueuesOf now ri d rest s (k + 1) (acts ++ [.note (.never ri r)] ++ neverActs now ri d r)
    else
    let s := { s with waiting := s.waiting ++ [r] }
    let acts := acts ++ [.note (.enqueued ri r)]
    match (d.classAt? c).bind (·.maxWait) with
    | some mw =>
      if timeLimit ≤ now + mw then (s, k + 1, acts ++ [.fail .timeBound], true)
      else enqueuesOf now ri d rest s (k + 1)
        (acts ++ [.ins ri k "wait-timeout" { time := now + mw, event := 0, payload := [], kind := .waitTimeout ri k }])
    | none => enqueuesOf now ri d rest s (k + 1) acts

/-- The grants of a resource, in grant order, under the acting faults `fs` (format 2's
`applyGrants`, Format2.lean:1672-1702): a `use`'s service time is drawn from its effective demand
and scaled by the demand factor and the `scale-demand` factor. -/
def grantsOf (fs : List Fault) (now ri : Nat) (d : Res.ResourceDecl) : List (Res.Out Nat RInfo) → List Act
  | [] => []
  | .granted r occ :: rest =>
    let waited := now - r.since
    [Act.rm ri r.id] ++
      (match r.kind with
       | .use =>
         let (num, den) := d.demandFactor.at occ
         match effScale fs ri with
         | none => [Act.fail (.scaleBound ri)]
         | some (sn, sd) => [Act.hole ri r (effDemand fs r.owner r.info.site r.info.demand) waited (num * sn) (den * sd)]
       | .acquire => [Act.ins ri r.id "granted" (answerEntry now d r r.info.thenEv [("waited", .int waited)])]) ++
      [Act.note (.granted ri r waited)] ++ grantsOf fs now ri d rest
  | _ :: rest => grantsOf fs now ri d rest

/-- The requests a bound removed, in removal order (format 2's `applyRemoved`,
Format2.lean:1704-1720). -/
def removedOf (now ri : Nat) (d : Res.ResourceDecl) : List RReq → List Act
  | [] => []
  | r :: rest =>
    let waited := now - r.since
    let reason : Option String := match d.overflow with
      | .refuse => some "bound"
      | .drop => none
      | .shedOldest => some "shed"
    [Act.rm ri r.id] ++
      (match reason, r.info.refused with
       | some why, some ev =>
         [Act.ins ri r.id "refused" (answerEntry now d r ev [("waited", .int waited), ("reason", .str why)])]
       | _, _ => []) ++
      [Act.note (.removed ri r waited)] ++ removedOf now ri d rest

/-- Settle resource `ri` (declared as `d`) with its operations, under the acting faults `fs`:
releases, enqueues, grants and bounds (these two of the resource as `fs` leave it, `effDecl`).
The flag says whether settling stops (a failure). -/
def settleOne (fs : List Fault) (now ri : Nat) (d : Res.ResourceDecl) (ops : List (Nat × WOp)) (w : World) :
    World × List Act × Bool :=
  match w.res[ri]? with
  | none => (w, [], false)
  | some s =>
    -- the capacity in effect (format 2 sets it at each edge of a `set-capacity` window)
    let s0 := { s with capacity := effCap fs ri d }
    let rels := ops.filterMap fun (m, o) => match o with
      | .release r c n => if r == ri then some (m, c, n) else none
      | _ => none
    let reqs := ops.filterMap fun (m, o) => match o with
      | .req r c n kind info => if r == ri then some (m, c, n, kind, info) else none
      | _ => none
    let r1 := releasesOf ri rels s0 []
    if r1.2.2 then (w, r1.2.1, true) else
    let r2 := enqueuesOf now ri d reqs r1.1 w.nextReq r1.2.1
    if r2.2.2.2 then (w, r2.2.2.1, true) else
    let r3 := Res.grantLoop (effDecl fs ri d) r2.1.waiting.length r2.1 []
    let r4 := Res.bounds (effDecl fs ri d) r3.1.waiting
    ({ w with res := w.res.set ri { r3.1 with waiting := r4.1 }, nextReq := r2.2.1 },
      r2.2.2.1 ++ grantsOf fs now ri d r3.2 ++ removedOf now ri d r4.2, false)

/-- Settle the resources of `rs` (with their indices) that have an operation or are `touched`,
in declaration order, stopping at a failure. -/
def settleAll (fs : List Fault) (now : Nat) (ops : List (Nat × WOp)) (touched : List Nat) :
    List (Nat × Res.ResourceDecl) → World → List Act → World × List Act
  | [], w, acts => (w, acts)
  | (ri, d) :: rest, w, acts =>
    if touched.contains ri || ops.any (fun p => p.2.res == ri) then
      let (w', acts', stop) := settleOne fs now ri d ops w
      if stop then (w', acts ++ acts') else settleAll fs now ops touched rest w' (acts ++ acts')
    else settleAll fs now ops touched rest w acts

/-- The resource faults acting in world `w`, in fault order. -/
def Sys.acting (sys : Sys) (w : World) : List Fault :=
  ((List.range sys.faults.length).zip sys.faults).filterMap fun p =>
    if w.active.contains p.1 then some p.2 else none

/-- **Settling**: the world after the operations `ops` (and the `touched` resources) are settled
at `now`, under the resource faults acting in `w`, and the actions on the queue, in order. -/
def settle (sys : Sys) (now : Nat) (ops : List (Nat × WOp)) (touched : List Nat) (w : World) :
    World × List Act :=
  settleAll (sys.acting w) now ops touched ((List.range sys.resources.length).zip sys.resources) w []

end Exegra.Core.Behav
