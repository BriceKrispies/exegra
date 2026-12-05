import Exegra.V2.B.Info

/-!
Settling, recorded: the calculus's settle repeated with format 2's records, reusing the legacy
`settle`, `settleOne` and `applyGrants` (`V2/Effects.lean`).
-/

namespace Exegra.V2.B

open Exegra

/-! ### Settling, recorded -/

/-- The sequence number of a calculus request id: the sequence number format 2 gave the request
when it was enqueued (its id there). -/
def seqOf (rs : List (Nat × Nat)) (rid : Nat) : Nat := ((rs.find? (·.1 == rid)).map (·.2)).getD rid

/-- A calculus request as format 2's request. -/
def reqOf (I : Info) (rs : List (Nat × Nat)) (r : Core.Behav.RReq) : Res.Req String ReqInfo :=
  { id := seqOf rs r.id, owner := I.key r.owner, cls := r.cls, units := r.units, since := r.since,
    kind := r.kind,
    info := { requester := I.addr r.owner, requesterKey := I.key r.owner, thenEv := I.event r.info.thenEv,
              refused := r.info.refused.map I.event,
              payload := r.info.payload.map fun (f, v) => (I.field f, toValue v),
              demand := .fixed 0, stream := "" } }

/-- The calculus world as format 2's resources. -/
def resourcesOf (I : Info) (w : Core.Behav.World) (rs : List (Nat × Nat)) : List (String × Res.RState String ReqInfo) :=
  I.input.resources.zipIdx.map fun (d, ri) =>
    (d.id, match w.res[ri]? with
      | some s =>
        { capacity := s.capacity,
          holds := s.holds.map fun h => { owner := I.key h.owner, cls := h.cls, units := h.units,
                                          req := h.req.map (seqOf rs) },
          waiting := s.waiting.map (reqOf I rs) }
      | none => { capacity := d.capacity, holds := [], waiting := [] })

/-- What the recording of settling keeps. -/
structure WSt where
  pairs : List (CEntry × PMeta)
  seq : Nat
  book : Book
  draws : List Draw := []
  recs : List ResRecord := []
  rs : List (Nat × Nat)
  /-- The entries phase 2 emitted, with their bookkeeping, in order (inserted at their `put`). -/
  emitted : List (CEntry × PMeta) := []
  /-- The messages phase 2 sent, in order. -/
  sends : List SMeta := []
  /-- The world as filling sees it (the last delivery of each ordered link queue). -/
  lw : Core.Behav.World := {}
  lq : LQIds := []
  /-- The message the last link action named. -/
  cur : Nat := 0
  links : List LinkRec := []

/-- A world draw from book `b`, with the record format 2's `sample` keeps (`Exec.drawW`). -/
def drawWB (h : (Nat × Nat × Nat) × Core.Behav.Dist) (b : Book) : Nat × Book × List Draw :=
  let (v, b') := Core.Behav.Exec.drawW h b
  let name := b.siteName h.1
  let drew := match h.2 with
    | .fixed _ => false
    | d => d.wf && b.seed.isSome
  match drew, b.seed with
  | true, some seed =>
    (v, b', [{ stream := name, index := b.count name, value := Random.draw seed name (b.count name) }])
  | _, _ => (v, b', [])

/-- A world draw, recorded. -/
def drawWRec (h : (Nat × Nat × Nat) × Core.Behav.Dist) (st : WSt) : Nat × WSt :=
  let (v, b', ds) := drawWB h st.book
  (v, { st with book := b', draws := st.draws ++ ds })

/-- A link queue key as format 2 names it: `""`, or the receiver's machine key. -/
def keyStr (I : Info) : Option Nat → String
  | none => ""
  | some r => I.key r

/-- A link record. -/
def lrec (I : Info) (l : Nat) (k : Option Nat) (mid : Nat) (action : String) (now size : Nat) : LinkRec :=
  { link := (I.input.links.getD l default).id, queue := keyStr I k, message := mid, action, atTime := now, size }

/-- The message of a failure of settling. -/
def settleErrText (I : Info) (sys : Core.Behav.Sys) : Core.Behav.Err → String
  | .release ri m c n held =>
    let d := sys.resources.getD ri default
    s!"Instance \"{I.key m}\" releases {n} units of \"{d.id}\" class \"{Core.Behav.classId d c}\" but holds {held}."
  | .serviceBound ri => s!"Value service time of \"{(sys.resources.getD ri default).id}\" exceeds 2^53."
  | .scaleBound ri => s!"Value demand scale of \"{(sys.resources.getD ri default).id}\" exceeds 2^32."
  | err => errText err

/-- Settling at `now`, recorded: the actions of `settle` (or `worldStep`) performed on the queue
with its bookkeeping, as format 2's `settleOne`, `applyGrants` and `applyRemoved` perform them
(Format2.lean:1654-1766): sequence numbers in order, the resource records, and the draws. -/
def actsRec (I : Info) (sys : Core.Behav.Sys) (now : Nat) : List Core.Behav.Act → WSt → Except String WSt
  | [], st => .ok st
  | a :: as, st =>
    let dOf (ri : Nat) : Res.ResourceDecl := sys.resources.getD ri default
    let rec_ (ri : Nat) (r : Core.Behav.RReq) (rs : List (Nat × Nat)) (action : String) : ResRecord :=
      resRec (dOf ri).id (dOf ri) (reqOf I rs r) action now
    match a with
    | .note (.released ri c n) =>
      let rr : ResRecord :=
        { resource := (dOf ri).id, cls := Core.Behav.classId (dOf ri) c, request := none,
          action := "released", atTime := now, waited := none, served := none, reason := none,
          units := some n }
      actsRec I sys now as { st with recs := st.recs ++ [rr] }
    | .note (.enqueued ri r) =>
      let rs := (r.id, st.seq) :: st.rs
      actsRec I sys now as { st with rs, seq := st.seq + 1, recs := st.recs ++ [rec_ ri r rs "enqueued"] }
    | .note (.granted ri r waited) =>
      actsRec I sys now as { st with recs := st.recs ++ [{ rec_ ri r st.rs "granted" with waited := some waited }] }
    | .note (.removed ri r waited) =>
      let (action, reason) : String × Option String := match (dOf ri).overflow with
        | .refuse => ("refused", some "bound")
        | .drop => ("dropped", none)
        | .shedOldest => ("shed", some "shed")
      actsRec I sys now as { st with recs := st.recs ++ [{ rec_ ri r st.rs action with waited := some waited, reason }] }
    | .note (.completed ri r waited served) =>
      let rr : ResRecord := { rec_ ri r st.rs "completed" with waited := some waited, served := some served }
      actsRec I sys now as { st with recs := st.recs ++ [rr] }
    | .note (.never ri r) =>
      -- refused when made (format 2's `settleOne`): numbered as an enqueued request is
      let rs := (r.id, st.seq) :: st.rs
      let rr : ResRecord := { rec_ ri r rs "refused" with waited := some 0, reason := some "never" }
      actsRec I sys now as { st with rs, seq := st.seq + 1, recs := st.recs ++ [rr] }
    | .note (.timedOut ri r waited) =>
      let rr : ResRecord := { rec_ ri r st.rs "timed-out" with waited := some waited, reason := some "timeout" }
      actsRec I sys now as { st with recs := st.recs ++ [rr] }
    | .ins ri rid outcome e =>
      let kind : EntryKind := match e.kind with
        | .waitTimeout _ _ => .waitTimeout (dOf ri).id (seqOf st.rs rid)
        | _ => .event
      let mt : PMeta := { seq := st.seq, sched := e.time, src := .resource (dOf ri).id (seqOf st.rs rid) outcome,
                          target := e.target.map I.addr, kind }
      actsRec I sys now as { st with pairs := insertP st.pairs (e, mt), seq := st.seq + 1 }
    | .hole ri r dm waited num den =>
      let (v, st) := drawWRec ((r.owner, r.info.site.1, r.info.site.2), dm) st
      let served := Core.Behav.ceilDiv (v * num) den
      if Core.Behav.timeLimit ≤ served then .error s!"Value service time of \"{(dOf ri).id}\" exceeds 2^53."
      else if Core.Behav.timeLimit ≤ now + served then .error "Value time exceeds 2^53."
      else
        let e : CEntry := { time := now + served, event := 0, payload := [], kind := .serviceDone ri r waited served }
        let mt : PMeta := { seq := st.seq, sched := now + served,
                            src := .resource (dOf ri).id (seqOf st.rs r.id) "service-done",
                            kind := .serviceDone (dOf ri).id (reqOf I st.rs r) waited served }
        actsRec I sys now as { st with pairs := insertP st.pairs (e, mt), seq := st.seq + 1 }
    | .rm ri rid =>
      actsRec I sys now as { st with pairs := st.pairs.filter (fun p => p.1.kind != .waitTimeout ri rid) }
    | .fail err => .error (settleErrText I sys err)
    -- instance faults run on the legacy interpreter (`Elab.elab` refuses them)
    | .inst _ => .error "internal: an operation on an instance in a recorded run"
    | .put e =>
      match e.kind with
      | .linkDone l k =>
        let lid := (I.input.links.getD l default).id
        -- a send's transfer (its message and entry numbered in phase 2), or the next waiting
        -- message of a queue whose transfer ended (numbered now)
        let (mid, sent, eseq, sends, seq, lq) : Nat × Nat × Nat × List SMeta × Nat × LQIds := match st.sends with
          | x :: rest => (x.mid, now, x.eseq, rest, st.seq, st.lq)
          | [] =>
            let (it, ws) := st.lq.get l k
            let w := ws.headD (0, 0)
            (w.1, w.2, st.seq, [], st.seq + 1, st.lq.set l k (it, ws.drop 1))
        let lq := lq.set l k (some (mid, sent), (lq.get l k).2)
        let mt : PMeta := { seq := eseq, sched := e.time, src := .link lid mid, kind := .linkDone lid (keyStr I k) mid }
        actsRec I sys now as { st with pairs := insertP st.pairs (e, mt), sends, seq, lq, cur := mid }
      | _ =>
        match st.emitted with
        | p :: rest => actsRec I sys now as { st with pairs := insertP st.pairs p, emitted := rest }
        | [] => .error "internal: an emitted entry without its record"
    | .note (.lstarted l k m) =>
      actsRec I sys now as { st with links := st.links ++ [lrec I l k st.cur "started" now m.size] }
    | .note (.lqueued l k m) =>
      match st.sends with
      | x :: rest =>
        let (it, ws) := st.lq.get l k
        actsRec I sys now as { st with sends := rest, lq := st.lq.set l k (it, ws ++ [(x.mid, now)]), cur := x.mid,
                                       links := st.links ++ [lrec I l k x.mid "queued" now m.size] }
      | [] => .error "internal: a queued message without its record"
    | .note (.llost l k m oldest) =>
      let (it, ws) := st.lq.get l k
      let (lost, ws') := if oldest then (ws.headD (0, 0), ws.drop 1) else (ws.getLastD (0, 0), ws.dropLast)
      actsRec I sys now as { st with lq := st.lq.set l k (it, ws'), links := st.links ++ [lrec I l k lost.1 "lost" now m.size] }
    | .note (.ltransferred l k m) =>
      let (it, ws) := st.lq.get l k
      let mid := (it.map (·.1)).getD 0
      actsRec I sys now as { st with lq := st.lq.set l k (none, ws), cur := mid,
                                     links := st.links ++ [lrec I l k mid "transferred" now m.size] }
    | .prop l k ord lat m =>
      let L := I.input.links.getD l default
      -- a message sent in phase 2 (numbered and drawn there), or the message whose transfer ended
      let (mid, eseq, v, st) : Nat × Nat × Nat × WSt := match st.sends with
        | x :: rest => (x.mid, x.eseq, x.lat, { st with sends := rest })
        | [] =>
          let (v, st) := drawWRec (Core.Behav.linkSite l, lat) st
          (st.cur, st.seq, v, { st with seq := st.seq + 1 })
      let t := if ord then max (now + v) ((st.lw.lq l k).last.getD 0) else now + v
      if Core.Behav.timeLimit ≤ t then .error "Value time exceeds 2^53." else
      let lw := if ord then st.lw.setLq l k { st.lw.lq l k with last := some t } else st.lw
      let mt : PMeta := { seq := eseq, sched := t, src := .link L.id mid, target := m.target.map I.addr,
                          sender := m.sender.map I.addr }
      actsRec I sys now as { st with pairs := insertP st.pairs (Core.Behav.propEntry t m, mt), lw,
                                     links := st.links ++ [lrec I l k mid "propagated" now m.size] }

/-- A calculus configuration with its bookkeeping, as a format-2 configuration (`rs` maps the
calculus's request ids to format 2's). -/
def toConf (I : Info) (c : Core.Behav.Cfg) (metas : List PMeta) (b : Book) (rs : List (Nat × Nat) := [])
    (created : List Nat := []) (rcs : List (String × Nat) := []) (lq : LQIds := []) : Conf :=
  let I := I.withKeys c.machines
  let msgOf (m : Core.Behav.Msg) (idt : Nat × Nat) : Msg :=
    { id := idt.1, event := I.event m.event, payload := payloadValue I m.payload, size := m.size, sentAt := idt.2,
      target := m.target.map I.addr, sender := m.sender.map I.addr }
  { time := c.time,
    -- format 2's machines: the instances laid out at the start, then the keyed instances in
    -- creation order
    machines := ((c.machines.zipIdx).filterMap fun (ms, m) =>
        if Elab.isKeyed (I.beh m) then none else some (I.key m, toMachine I m ms)) ++
      created.filterMap fun m => (c.machines[m]?).map fun ms => (I.key m, toMachine I m ms),
    insts := insts I c.machines,
    pending := (c.pending.zip metas).map fun (e, mt) => toEntry I e mt,
    resources := resourcesOf I c.world rs, routeCounters := rcs, streams := b.counts,
    -- the link queues, in creation order, with format 2's message ids and sending times
    lqueues := c.world.links.map fun ((l, k), q) =>
      let (it, ws) := lq.get l k
      (((I.input.links.getD l default).id, keyStr I k),
        { inTransfer := q.inTransfer.map fun m => msgOf m (it.getD (0, 0)),
          waiting := (q.waiting.zipIdx).map fun (m, j) => msgOf m (ws.getD j (0, 0)),
          lastDelivery := q.last }),
    -- format 2's `active`: the windowed resource faults acting, in fault order
    active := (I.env.faults.zipIdx).filterMap fun (f, k) =>
      if f.window.isSome && c.world.active.contains k then some f.id else none }

/-- Format 2's message for the first of `srcs` its evaluator fails on, or `fallback`. -/
def msgOf (I : Info) (view : Conf) (mk : String) (inst payload : Value) (time : Nat)
    (srcs : List String) (fallback : String) : String :=
  match srcs.findSome? (fun src => match evalIn I.env src view view mk inst payload time with
      | .error m => some m
      | .ok _ => none) with
  | some m => m
  | none => fallback

/-- The expression of computed units, if any. -/
def unitsSrcs : UnitsIn → List String
  | .expr src => [src]
  | .lit _ => []

/-- The expression sources of a format-2 effect, in evaluation order. -/
def effSrcs : Effect → List String
  | .set _ (some (.str src)) => [src]
  | .request _ _ _ u _ _ _ pl => unitsSrcs u ++ pl.filterMap fun (_, v) => match v with
    | .str src => some src
    | _ => none
  | .release _ _ u => unitsSrcs u
  | .timer _ (.expr src _) _ pl => src :: pl.filterMap fun (_, v) => match v with
    | .str src => some src
    | _ => none
  | .emit _ _ pl _ | .timer _ _ _ pl => pl.filterMap fun (_, v) => match v with
    | .str src => some src
    | _ => none
  | .send _ size pl _ _ _ => (match size with | .expr src => [src] | _ => []) ++ pl.filterMap fun (_, v) =>
    match v with
    | .str src => some src
    | _ => none
  | _ => []

end Exegra.V2.B
