import Exegra.V2.B.Settle

/-!
One calculus step, recorded (`stepRec`): the step repeated with the calculus's functions and
format 2's records. Reuses `runEffects` and `delayOf` (`V2/Effects.lean`) and `replies`
(`V2/Interp.lean`) of the legacy interpreter.
-/

namespace Exegra.V2.B

open Exegra

/-! ### One step, recorded -/

/-- What a committed step records, and the queue after it with its bookkeeping. -/
structure Out where
  kind : Kind2
  fired : List Fired2 := []
  ignored : List Ignored2 := []
  faults : List FaultRecord := []
  responsible : List String := []
  draws : List Draw := []
  pairs : List (CEntry × PMeta)
  seq : Nat
  book : Book
  resources : List ResRecord := []
  rs : List (Nat × Nat) := []
  /-- The keyed instances created so far, in creation order, and format 2's route counters. -/
  created : List Nat := []
  rcs : List (String × Nat) := []
  /-- The head as the step's record shows it (with its routes, when the step decided them). -/
  head : Option Entry := none
  /-- The step's link records, and the message ids of the link queues after it. -/
  links : List LinkRec := []
  lq : LQIds

inductive SR where
  | ok (o : Out)
  /-- A failed step: its kind, its message, and the head as its record shows it (`none`: as
  queued). -/
  | fail (kind : Kind2) (msg : String) (head : Option Entry := none)

/-- The state of the recording of one winner's effects. -/
structure ESt where
  own : Core.Behav.MState
  sets : List SetRecord := []
  emits : List EmitRecord := []
  outs : List (CEntry × PMeta) := []
  seq : Nat
  book : Book
  draws : List Draw := []
  ops : List (Nat × Core.Behav.WOp) := []
  /-- The outcomes of the sends still to record, and the messages sent so far. -/
  plan : List LOut := []
  sends : List SMeta := []

/-- The draw slot of effect `j` of transition `ti` of machine `m`, if it is sampled. -/
def slotOf (sys : Core.Behav.Sys) (m ti j : Nat) : Option Nat :=
  sys.samples.findIdx? fun s => s.1 == m && s.2.1 == ti && s.2.2.1 == j

/-- Record the draw of a sampled effect (format 2's `drawNext`). -/
def drawRec (sys : Core.Behav.Sys) (b0 : Book) (m ti j : Nat) (st : ESt) : ESt :=
  match slotOf sys m ti j, b0.seed with
  | some k, some seed =>
    let name := b0.names.getD k ""
    let idx := st.book.count name
    { st with book := st.book.bump name,
              draws := st.draws ++ [{ stream := name, index := idx, value := Random.draw seed name idx }] }
  | _, _ => st

/-- The messages of one send, one per receiver, recorded (WG-5683): format 2 numbers each message
(`m.id = seq`), then the entry its send creates (propagated or started); a propagated message draws
its latency (`latency:{link}`) here, in effect order. `none`: the send fails. -/
def sendsRec (I : Info) (L : Core.Behav.Link) (l : Nat) (msg : Core.Behav.Msg) (time : Nat) :
    List (Option Nat × Option Nat) → ESt → Option ESt
  | [], st => some st
  | _ :: rest, st =>
    match st.plan with
    | [] => none
    | .f :: _ => none
    | o :: plan =>
      let mid := st.seq
      let er : EmitRecord :=
        { event := I.event msg.event, time := (↑time : Rat), seq := mid, payload := payloadValue I msg.payload }
      let st := { st with plan, emits := st.emits ++ [er] }
      match o with
      | .q => sendsRec I L l msg time rest { st with seq := mid + 1, sends := st.sends ++ [({ mid := mid, eseq := 0, lat := 0 } : SMeta)] }
      | .s => sendsRec I L l msg time rest { st with seq := mid + 2, sends := st.sends ++ [({ mid := mid, eseq := mid + 1, lat := 0 } : SMeta)] }
      | _ =>
        let (v, book, drs) := drawWB (Core.Behav.linkSite l, L.latency) st.book
        sendsRec I L l msg time rest
          { st with seq := mid + 2, book := book, draws := st.draws ++ drs,
                    sends := st.sends ++ [({ mid := mid, eseq := mid + 1, lat := v } : SMeta)] }

/-- Format 2's message for a computed timer delay that is not a whole number of at least 0
(`delayOf`). -/
def delayText (I : Info) (n : Nat) (v : Core.Behav.Val) : String :=
  let got := match toValue v with
    | .num x => Json.write (.num x)
    | w => w.typeName
  s!"Delay of timer \"{I.timerName n}\" must be a whole number of at least 0, got {got}."

/-- Format 2's message for a size that is not an integer in `[0, 2^40)` (`sizeOf`). -/
def sizeText (I : Info) (ev : Nat) (v : Core.Behav.Val) : String :=
  let got := match toValue v with
    | .num x => Json.write (.num x)
    | w => w.typeName
  s!"Size of emit \"{I.event ev}\" must be an integer in [0, 2^40), got {got}."

/-- Format 2's message for computed units that are not a whole number in `[1, 2^32)` (`unitsVal`). -/
def unitsText (I : Info) (ri : Nat) (v : Core.Behav.Val) : String :=
  let got := match toValue v with
    | .num x => Json.write (.num x)
    | w => w.typeName
  s!"Effect units of \"{(I.input.resources.getD ri default).id}\" evaluated to {got}, not a whole number in [1, 2^32)."

/-- The effects of one winner, recorded: the calculus's `runEffects`, repeated with the records
format 2 keeps. `.error (j, err)`: effect `j` fails with `err`.

`fin` is the machine's variables in the configuration `Exec.step` committed, when it committed:
the value of the last `set` of a variable is then read from there instead of being evaluated a
second time (the scheduler has already evaluated it, and no other machine writes this machine's
variables in a step). `commitRec` still checks the recorded queue against the committed one. -/
def effRec (I : Info) (sys : Core.Behav.Sys) {S : Core.Behav.Sig} {me : Fin S.machines} (b0 : Book)
    (c0 : Core.Behav.Cfg) (e : CEntry) (mt0 : PMeta) (b : BehaviorIn) (t : TransitionIn) (ti : Nat)
    (fin : Option (List Core.Behav.Val)) :
    Nat → List (Core.Behav.Effect S me) → List Effect → ESt → Except (Nat × Core.Behav.Err) ESt
  | _, [], _, st => .ok st
  | j, eff :: rest, leff :: lrest, st =>
    let m := me.val
    let cx := Core.Behav.ctxOf c0 e st.own
    let time := c0.time
    let next (st : ESt) := effRec I sys b0 c0 e mt0 b t ti fin (j + 1) rest lrest st
    let sampled := leff matches .sample ..
    let st := if sampled then drawRec sys b0 m ti j st else st
    match eff, (match leff with | .sample name _ => Effect.set name none | l => l) with
    | .set v rhs, .set name _ =>
      let setLater := rest.any fun x => match x with
        | .set w _ => w.val == v.val
        | _ => false
      let committed : Option Core.Behav.Val := if setLater then none else fin.bind (·[v.val]?)
      let val : Except Core.Behav.Err Core.Behav.Val := match committed with
        | some x => .ok x
        | none => match rhs.eval cx with
          | .error err => .error err
          | .ok x => Core.Behav.Val.check ((S.vars me).get v) x
      match val with
      | .error err => .error (j, err)
      | .ok x =>
          if v.val < st.own.vars.length then
            let before := (st.own.vars[v.val]?.map toValue).getD .undef
            next { st with own := { st.own with vars := st.own.vars.set v.val x },
                           sets := st.sets ++ [{ varName := name, before, after := toValue x }] }
          else .error (j, .shape)
    | .emit ev after pl, _ | .reply ev after pl, _ =>
      let st := drawRec sys b0 m ti j st
      if Core.Behav.timeLimit ≤ time + after then .error (j, .timeBound) else
      match Core.Behav.evalPayload cx pl with
      | .error err => .error (j, err)
      | .ok vs =>
        let isReply := match eff with | .reply .. => true | _ => false
        if isReply && e.sender.isNone then .error (j, Core.Behav.Err.noRequester) else
        let ent : CEntry :=
          if isReply then { time := time + after, event := ev, payload := vs, target := e.sender, sender := some m,
                            inc := e.senderInc, senderInc := some st.own.inc }
          else { time := time + after, event := ev, payload := vs, sender := some m, senderInc := some st.own.inc }
        let mt : PMeta := { seq := st.seq, sched := time + after, src := .transition t.id b.id,
                            target := if isReply then mt0.sender else none, sender := some (I.addr m) }
        let er : EmitRecord := { event := I.event ev, time := (↑(time + after) : Rat), seq := st.seq, payload := payloadValue I vs }
        next { st with outs := st.outs ++ [(ent, mt)], seq := st.seq + 1, emits := st.emits ++ [er] }
    | .timer n after ev pl, _ =>
      let st := drawRec sys b0 m ti j st
      match after.eval cx n with
      | .error err => .error (j, err)
      | .ok after =>
      if Core.Behav.timeLimit ≤ time + after then .error (j, .timeBound) else
      match Core.Behav.evalPayload cx pl with
      | .error err => .error (j, err)
      | .ok vs =>
        let ent : CEntry := { time := time + after, event := ev, payload := vs, target := some m, timer := some n,
                              inc := some st.own.inc }
        let name := I.timerName n
        let mt : PMeta := { seq := st.seq, sched := time + after, src := .timer b.id (I.inst m) name,
                            target := some (I.addr m), timer := some s!"{I.key m}/{name}" }
        let er : EmitRecord := { event := I.event ev, time := (↑(time + after) : Rat), seq := st.seq, payload := payloadValue I vs }
        next { st with outs := st.outs.filter (fun p => p.1.timer != some n) ++ [(ent, mt)], seq := st.seq + 1,
                       emits := st.emits ++ [er] }
    | .cancel n, _ => next { st with outs := st.outs.filter (fun p => p.1.timer != some n) }
    | .request ri ci units ux kind thenEv refused demand site pl, _ =>
      match Core.Behav.unitsOfE cx ri units ux with
      | .error err => .error (j, err)
      | .ok n =>
      match Core.Behav.evalPayload cx pl with
      | .error err => .error (j, err)
      | .ok vs => next { st with ops := st.ops ++ [(m, .req ri ci n kind { thenEv, refused, payload := vs, demand, site })] }
    | .release ri ci units ux, _ =>
      match Core.Behav.unitsOfE cx ri units ux with
      | .error err => .error (j, err)
      | .ok n => next { st with ops := st.ops ++ [(m, .release ri ci n)] }
    | .send ev l fan rp sz chk pl, _ =>
      -- a send over a link (Format2.lean:1513-1549): its size (a draw at a draw site), its
      -- payload, its target, then one message per receiver
      let st := drawRec sys b0 m ti j st
      match Core.Behav.sizeOfE cx ev chk sz with
      | .error err => .error (j, err)
      | .ok size =>
        match Core.Behav.evalPayload cx pl with
        | .error err => .error (j, err)
        | .ok vs =>
          match Core.Behav.replyTo rp e with
          | .error err => .error (j, err)
          | .ok tg =>
            match sys.links[l]? with
            | none => next st
            | some L =>
              let msg : Core.Behav.Msg := { event := ev, payload := vs, size, target := tg, sender := some m }
              match sendsRec I L l msg time (Core.Behav.receiversOf L (fan || L.fanout) c0.machines msg) st with
              | none => .error (j, .timeBound)
              | some st => next st
    | _, _ => .error (j, .shape)
  | j, _ :: _, [], _ => .error (j, .shape)

/-- Phase 1 for one machine, recorded as format 2's `scan` records it: the winning transition (with
the `enabled` records of a fault-only one), the transitions considered, whether a true guard was
disabled, whether a guard was false, and the `disabled` records. `.error (ti, err)`: the guard of
transition `ti` fails. -/
def scanRec (I : Info) (sys : Core.Behav.Sys) (m : Fin sys.sig.machines) (c0 : Core.Behav.Cfg) (e : CEntry)
    (own : Core.Behav.MState) (state : String) (ev : String) (time : Nat) :
    List (TransitionIn × Nat) → List String → Bool → Bool → List FaultRecord →
    Except (Nat × Core.Behav.Err) (Option (Nat × List FaultRecord) × List String × Bool × Bool × List FaultRecord)
  | [], considered, dis, gf, recs => .ok (none, considered, dis, gf, recs)
  | (t, ti) :: ts, considered, dis, gf, recs =>
    if t.source != state || t.on != ev then scanRec I sys m c0 e own state ev time ts considered dis gf recs
    else
      let enablers := targeting I.env.faults "enable-transition" t.id time
      if t.faultOnly && enablers.isEmpty then scanRec I sys m c0 e own state ev time ts considered dis gf recs
      else
        let considered := considered ++ [t.id]
        let disablers := targeting I.env.faults "disable-transition" t.id time
        match (sys.trans m)[ti]? with
        | none => .error (ti, .shape)
        | some tr =>
          match tr.guard.eval (Core.Behav.ctxOf c0 e own) with
          | .error err => .error (ti, err)
          | .ok (.bool false) => scanRec I sys m c0 e own state ev time ts considered dis true recs
          | .ok (.bool true) =>
            if !disablers.isEmpty then
              scanRec I sys m c0 e own state ev time ts considered true gf
                (recs ++ disablers.map fun d => { fault := d.id, effect := .disabled })
            else .ok (some (ti, if t.faultOnly then enablers.map (fun d => { fault := d.id, effect := .enabled }) else []),
                      considered, dis, gf, recs)
          | .ok _ => .error (ti, .sort)

/-- The machines a delivered entry addresses in behaviour `b` (format 2's `addressed`): `none`
when it addresses another behaviour. The instances are the live machines of `b` in `ms0`; a route
decided for the entry picks one of them. -/
def addressedM (I : Info) (ms0 : List Core.Behav.MState) (mt0 : PMeta) (e : CEntry) (j : Nat)
    (b : BehaviorIn) : Option (List Nat) :=
  let all := (List.range (Elab.instCount b)).map (Elab.machineOf I.behs j)
  let ms := all.filter fun m => (ms0[m]?.map (·.live)).getD false
  match mt0.target with
  | some a =>
    if a.behavior == b.id then
      some (ms.filter fun m => Json.write (I.inst m) == Json.write a.inst)
    else none
  | none =>
    match (e.routes.getD []).find? (fun r => all.contains r.2) with
    | some r => some [r.2]
    | none => some ms

/-- The route draws of delivering `e` from `c` (`Exec.drawsW` of `routeHoles`), with format 2's
records of them (`drawNext` from `route:{event}:{behavior}`). -/
def routeDrawsRec (sys : Core.Behav.Sys) (c : Core.Behav.Cfg) (e : CEntry) (b : Book) :
    List Nat × Book × List Draw :=
  (Core.Behav.routeHoles sys c e).foldl (fun (vs, bk, drs) h =>
    let (v, bk') := Core.Behav.Exec.drawW h bk
    let name := bk.siteName h.1
    let drew := match h.2 with
      | .fixed _ => false
      | d => d.wf
    let drs := match bk.seed with
      | some seed => if drew then drs ++ [{ stream := name, index := bk.count name,
                                            value := Random.draw seed name (bk.count name) }] else drs
      | none => drs
    (vs ++ [v], bk', drs)) ([], b, [])

/-- Format 2's route counters after the routes of an entry of event `ev` are decided from machine
states `ms`: each round-robin route whose behaviour has an instance counts one more. -/
def bumpCounters (I : Info) (sys : Core.Behav.Sys) (ms : List Core.Behav.MState) (ev : Nat)
    (rcs : List (String × Nat)) : List (String × Nat) :=
  (sys.routesOf ev).foldl (fun rcs (i, r) =>
    match r.by_ with
    | .roundRobin =>
      if (Core.Behav.instsOf ms r.group).isEmpty then rcs
      else
        let rin := (I.routes.getD i (0, default)).2
        bump rcs s!"{rin.event}:{rin.behavior}"
    | _ => rcs) rcs

/-- **One step, recorded.** From configuration `c` (sorted, its head `e` with bookkeeping `mt0`),
under `mask`, with book `b`: the records of the step and the queue after it, or the kind and the
format-2 message of the failure. -/
def stepRecWith (I : Info) (sys : Core.Behav.Sys) (mask : List Bool) (c : Core.Behav.Cfg) (metas : List PMeta)
    (seq taken : Nat) (b : Book) (dsOv : Option (List Nat)) (next : Option Core.Behav.Cfg := none)
    (rs : List (Nat × Nat) := []) (created : List Nat := []) (rcs : List (String × Nat) := [])
    (rvOv : Option (List Nat) := none) (lq : LQIds := []) : SR :=
  let I := I.withKeys c.machines
  match c.pending, metas with
  | e :: _, mt0 :: mrest =>
    if e.kind != .event then
      -- an entry of the world: its step, then settling (Format2.lean:2253-2280)
      let kind2 : Kind2 := match e.kind with
        | .serviceDone .. => .serviceDone
        | .faultEdge .. => .faultEdge
        | .restart .. => .faultEdge
        | .linkDone .. => .linkDone
        | _ => .waitTimeout
      -- a fault edge records the fault and what it changes (Format2.lean:2204-2210)
      let frecs : List FaultRecord := match e.kind with
        | .faultEdge fi _ =>
          let name := match (sys.faults[fi]?).map (·.kind) with
            | some .setCapacity => "capacity"
            | some .setClassLimit => "limit"
            | some .collapse => "collapsed"
            | some .scaleDemand => "scaled"
            | _ => "replaced"
          [{ fault := ((I.env.faults[fi]?).map (·.id)).getD "", effect := .other name }]
        | _ => []
      let p := Core.Behav.worldStep sys (c.popW e) e
      if !(sys.instActs e).isEmpty then
        -- a crash or a restart (EX-3, explored only): the entries it leaves keep their bookkeeping,
        -- a restart or notify entry it queues is new
        let fid := match e.kind with
          | .faultEdge fi _ | .restart fi _ => ((I.env.faults[fi]?).map (·.id)).getD ""
          | _ => ""
        match Core.Behav.fill (c.popW e) p.2 [] with
        | .error err => .fail kind2 (errText err)
        | .ok c' =>
          let step := fun (acc : List (CEntry × PMeta) × List (CEntry × PMeta) × Nat) (x : CEntry) =>
            let (out, old, sq) := acc
            match old.findIdx? (·.1 == x) with
            | some k => (out ++ [(x, (old.getD k (x, default)).2)], old.eraseIdx k, sq)
            | none =>
              let kind : EntryKind := match x.kind, x.target with
                | .restart _ k, some m => .restart fid (I.beh m).id (I.inst m) k
                | _, _ => .event
              (out ++ [(x, { seq := sq, sched := x.time, src := .fault fid, kind })], old, sq + 1)
          let (pairs, _, seq') := c'.pending.foldl step ([], c.pending.tail.zip mrest, seq)
          let frecs : List FaultRecord :=
            [{ fault := fid, effect := .other (match e.kind with | .restart .. => "restarted" | _ => "crashed") }]
          .ok { kind := kind2, pairs, seq := seq', book := b, faults := frecs,
                responsible := responsibleOf I.input "" [] frecs, created, rcs, lq }
      else
      match actsRec I sys e.time p.2 { pairs := c.pending.tail.zip mrest, seq, book := b, rs, lw := p.1, lq } with
      | .error msg => .fail kind2 msg
      | .ok ws => .ok { kind := kind2, pairs := ws.pairs, seq := ws.seq, book := ws.book, draws := ws.draws,
                        resources := ws.recs, rs := ws.rs, faults := frecs,
                        responsible := responsibleOf I.input "" [] frecs, created, rcs,
                        links := ws.links, lq := ws.lq }
    else
    let ev := I.event e.event
    let time := e.time
    let act := sys.active mask
    -- the routes, decided when the entry is first taken as head (Format2.lean:2283-2296)
    let (rv, b, rdraws) := routeDrawsRec sys c e b
    -- an exploration replays a label's own route draws
    let rv := rvOv.getD rv
    match Core.Behav.routeOf sys c e rv with
    | none => .fail .deliver "internal: the route draws do not fit"
    | some (.error (err, _)) => .fail .deliver (routeErrText I ev err)
    | some (.ok (c1, e1, _)) =>
    let I := I.withKeys c1.machines
    let created := created ++ (List.range c1.machines.length).filter fun m =>
      (c1.machines[m]?.map (·.live)).getD false && !((c.machines[m]?.map (·.live)).getD false)
    let rcs := if sys.toRoute e then bumpCounters I sys c.machines e.event rcs else rcs
    let mt0 : PMeta := if sys.toRoute e then
        { mt0 with routes := some ((e1.routes.getD []).map fun r => ((I.beh r.2).id, I.inst r.2)) }
      else mt0
    let att := c1.attemptsOf e.event + 1
    let tail := (c.pending.tail.zip mrest)
    let headE := toEntry I e mt0
    let payloadV := headE.payload
    let already := e.done.filterMap fun k => (I.env.faults[k]?).map (·.id)
    let drops := I.env.faults.filter (dropMatches ev att time)
    if act.any (fun p => p.2.hits [.drop, .lose] e.event att e.time) then
      let recs := drops.map fun f => { fault := f.id, effect := dropEffect f }
      .ok { kind := .drop, faults := recs, responsible := responsibleOf I.input ev [] recs, pairs := tail,
            seq, book := b, rs, draws := rdraws, created, rcs, head := some headE, lq }
    else
    match Core.Behav.delayFault act e1 att with
    | some (k, f) =>
      let fid := (I.env.faults[k]?.map (·.id)).getD ""
      let eff := (I.env.faults[k]?.map delayEffect).getD .delayed
      match Core.Behav.later e1 k f.by_ with
      | .error _ => .fail .delay "Value time exceeds 2^53." (some headE)
      | .ok cp =>
        let mt : PMeta := { mt0 with seq, copyOf := some (mt0.copyOf.getD mt0.seq) }
        let recs := [{ fault := fid, effect := eff }]
        .ok { kind := .delay, faults := recs, responsible := responsibleOf I.input ev [] recs,
              pairs := insertP tail (cp, mt), seq := seq + 1, book := b, rs, draws := rdraws, created, rcs,
              head := some headE, lq }
    | none =>
      let ds := dsOv.getD (Core.Behav.Exec.drawsOf sys mask c e rv b).1
      let R := sys.resolve ds
      let c0 := c1.popE e
      -- phase 1, behaviour by behaviour in input order, instance by instance
      let ph1 : Except String (List (Nat × Nat × List FaultRecord) × List Ignored2 × List FaultRecord) :=
        I.behs.zipIdx.foldlM (fun (ws, igs, recs) (bh, j) =>
          match addressedM I c1.machines mt0 e1 j bh with
          | none => .ok (ws, igs, recs)
          | some [] => .ok (ws, igs ++ [{ base := { behavior := bh.id, reason := .noTransition, considered := [] },
                                          inst := none }], recs)
          | some ms => ms.foldlM (fun (ws, igs, recs) m =>
              if h : m < R.sig.machines then
                let own := c0.machines.getD m { ctrl := 0, vars := [] }
                let state := (Elab.statesOf bh).getD own.ctrl ""
                match scanRec I R ⟨m, h⟩ c0 e own state ev time bh.transitions.zipIdx [] false false [] with
                | .error (ti, err) =>
                  let src := ((bh.transitions[ti]?).bind (·.guard)).toList
                  .error (msgOf I (toConf I c1 metas b rs created rcs lq) (I.key m) (I.inst m) payloadV time src (errText err))
                | .ok (some (ti, en), _, _, _, rs) => .ok (ws ++ [(m, ti, en)], igs, recs ++ rs ++ en)
                | .ok (none, considered, dis, gf, rs) =>
                  let reason := if dis then IgnoredReason.disabled else if gf then .guardFalse else .noTransition
                  .ok (ws, igs ++ [{ base := { behavior := bh.id, reason, considered }, inst := some (I.inst m) }], recs ++ rs)
              else .ok (ws, igs, recs)) (ws, igs, recs)) ([], [], [])
      match ph1 with
      | .error msg => .fail .deliver msg (some headE)
      | .ok (ws, ignored, recs) =>
        -- the calculus's settling of the step (its emits and sends in order, then the resources),
        -- whose sends' outcomes phase 2 records in effect order
        let calcR : Option (List Core.Behav.MState × Core.Behav.Emitted) :=
          match Core.Behav.winners R act c0 e1 with
          | .ok cws => (Core.Behav.phase2Fast R c0 e1 cws c1.machines).toOption
          | .error _ => none
        let (wacts, lw0) : List Core.Behav.Act × Core.Behav.World := match calcR with
          | some (cms, cbs) =>
            let r := Core.Behav.settleOut sys time cms (Core.Behav.inMachineOrder sys.sig.machines cbs) c0.world
            (r.2, r.1)
          | none => ([], c0.world)
        -- phase 2, winners in machine order, each from the start-of-step machine
        let ph2 : Except String (List Fired2 × List (Nat × Core.Behav.MState) × List (CEntry × PMeta) ×
            Nat × Book × List Draw × List (Nat × Core.Behav.WOp) × List LOut × List SMeta) :=
          ws.foldlM (fun (fired, mss, outs, seq, bk, drs, ops, pln, sds) (m, ti, _) =>
            if h : m < R.sig.machines then
              let bh := I.beh m
              match (R.trans ⟨m, h⟩)[ti]?, bh.transitions[ti]? with
              | some tr, some t =>
                let own := c0.machines.getD m { ctrl := 0, vars := [] }
                let fin := next.bind fun c' => (c'.machines[m]?).map (·.vars)
                match effRec I sys (me := ⟨m, h⟩) b c0 e mt0 bh t ti fin 0 tr.effects t.effects
                    { own, seq, book := bk, plan := pln, sends := sds } with
                | .error (_, .delay n v) => .error (delayText I n v)
                | .error (_, .units ri v) => .error (unitsText I ri v)
                | .error (_, .delayBound n) => .error s!"Delay of timer \"{I.timerName n}\" is 2^53 base units or more."
                | .error (j, err) =>
                  let view := toConf I { c1 with machines := c1.machines.set m own } metas b rs created rcs lq
                  .error (msgOf I view (I.key m) (I.inst m) payloadV time ((t.effects[j]?).map effSrcs |>.getD [])
                    (match err with
                     | .noRequester => s!"Effect replies to \"{ev}\", which has no requester."
                     | .size sev v => sizeText I sev v
                     | err => errText err))
                | .ok st =>
                  let f : Fired2 := { base := { behavior := bh.id, transition := t.id, source := t.source,
                                                target := t.target, guard := t.guard, sets := st.sets, emitted := st.emits },
                                      inst := I.inst m }
                  .ok (fired ++ [f], mss ++ [(m, { st.own with ctrl := tr.dst.val })], outs ++ st.outs,
                       st.seq, st.book, drs ++ st.draws, ops ++ st.ops, st.plan, st.sends)
              | _, _ => .error "internal: a winner without its transition"
            else .error "internal: a winner out of range") ([], [], [], seq, b, [], [], planOf wacts, [])
        match ph2 with
        | .error msg => .fail .deliver msg (some headE)
        | .ok (fired, _, outs, seq0, b0, drs0, _, _, sends) =>
          -- the commit: the pending entries of the timers the winners touched removed, then the
          -- emitted entries inserted by time in machine order
          let touched : List (Nat × Nat) := ws.flatMap fun (m, ti, _) =>
            if h : m < R.sig.machines then
              match (R.trans ⟨m, h⟩)[ti]? with
              | some tr => tr.effects.filterMap fun eff => match eff with
                | Core.Behav.Effect.timer n .. | Core.Behav.Effect.cancel n => some (m, n)
                | _ => none
              | none => []
            else []
          let kept := tail.filter fun p => !Core.Behav.isTimerOf touched p.1
          let faults := injectedOf mt0.src ++ recs
          -- settling the step's operations (Format2.lean:2173-2187)
          match actsRec I sys time wacts
              { pairs := kept, seq := seq0, book := b0, rs, emitted := outs, sends, lw := lw0, lq } with
          | .error msg => .fail .deliver msg (some headE)
          | .ok wst =>
          let pairs := wst.pairs
          let seq' := wst.seq
          let base : Out := { kind := .deliver, fired, ignored, faults, responsible := responsibleOf I.input ev fired faults,
                              draws := rdraws ++ drs0 ++ wst.draws, pairs, seq := seq', book := wst.book,
                              resources := wst.recs, rs := wst.rs, created, rcs, head := some headE,
                              links := wst.links, lq := wst.lq }
          -- a duplicate after a committed delivery
          match Core.Behav.dupFault act e1 att with
          | none => .ok base
          | some (k, f) =>
            match Core.Behav.later e1 k f.by_ with
            | .error _ => .fail .deliver "Value time exceeds 2^53." (some headE)
            | .ok cp =>
              let fid := (I.env.faults[k]?.map (·.id)).getD ""
              let mt : PMeta := { mt0 with seq := seq', copyOf := some (mt0.copyOf.getD mt0.seq) }
              .ok { base with pairs := insertP pairs (cp, mt), seq := seq' + 1,
                              faults := faults ++ [{ fault := fid, effect := .other "duplicated" }],
                              responsible := if base.responsible.contains fid then base.responsible
                                             else base.responsible ++ [fid] }
  | _, _ => .fail .deliver "internal: no head"

/-- One step recorded with the draws the scheduler makes. -/
def stepRec (I : Info) (sys : Core.Behav.Sys) (mask : List Bool) (c : Core.Behav.Cfg) (metas : List PMeta)
    (seq taken : Nat) (b : Book) (next : Option Core.Behav.Cfg := none) (rs : List (Nat × Nat) := [])
    (created : List Nat := []) (rcs : List (String × Nat) := []) (lq : LQIds := []) : SR :=
  stepRecWith I sys mask c metas seq taken b none next rs created rcs (lq := lq)

end Exegra.V2.B
