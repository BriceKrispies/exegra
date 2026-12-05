import Exegra.Core.Behav.System

/-! One step of the behaviour calculus: winners, phase 2 and the delivery of an entry. -/

namespace Exegra.Core.Behav

/-! ### One step -/

/-- The context of machine state `own` for the step delivering `e` from configuration `c`. -/
def ctxOf (c : Cfg) (e : Entry) (own : MState) : Ctx :=
  { snap := c.machines, time := c.time, own := own, payload := e.payload, world := c.world }

/-- The entry by which machine `m` hands operation `o` to the commit. -/
def opEntry (c : Cfg) (m : Nat) (o : WOp) : Entry :=
  { time := c.time, event := 0, payload := [], sender := some m, kind := .op o }

def evalPayload {S : Sig} {me : Fin S.machines} (cx : Ctx) :
    List (Nat × Expr S me) → Except Err (List (Nat × Val))
  | [] => .ok []
  | (f, x) :: rest => match x.eval cx with
    | .error err => .error err
    | .ok v => match evalPayload cx rest with
      | .error err => .error err
      | .ok vs => .ok ((f, v) :: vs)

/-- The size of a message from the value `v`: a non-negative integer, below `2^40` when `checked`
(format 2's `sizeOf`). -/
def sizeOfVal (checked : Bool) (ev : Nat) (v : Val) : Except Err Nat :=
  match v with
  | .int n => if 0 ≤ n ∧ (checked = false ∨ n < 1099511627776) then .ok n.toNat else .error (.size ev v)
  | _ => .error (.size ev v)

/-- The size of a message sent with event `ev`: `0` without a size expression. -/
def sizeOfE {S : Sig} {me : Fin S.machines} (cx : Ctx) (ev : Nat) (checked : Bool) :
    Option (Expr S me) → Except Err Nat
  | none => .ok 0
  | some x => match x.eval cx with
    | .error err => .error err
    | .ok v => sizeOfVal checked ev v

/-- Computed units from the value `v`: a whole number in `[1, 2^32)` (format 2's `unitsVal`). -/
def unitsOfVal (res : Nat) (v : Val) : Except Err Nat :=
  match v with
  | .int n => if 1 ≤ n ∧ n < 4294967296 then .ok n.toNat else .error (.units res v)
  | _ => .error (.units res v)

/-- The units of a request or release of resource `res`: the literal `units` without a units
expression, else the expression's value (`docs/fidelity.md`, "Computed resource units"). -/
def unitsOfE {S : Sig} {me : Fin S.machines} (cx : Ctx) (res units : Nat) :
    Option (Expr S me) → Except Err Nat
  | none => .ok units
  | some x => match x.eval cx with
    | .error err => .error err
    | .ok v => unitsOfVal res v

/-- The target of a send: for a reply, the sender of the delivered entry (format 2: "Effect replies
to …, which has no requester." when it has none). -/
def replyTo (reply : Bool) (e : Entry) : Except Err (Option Nat) :=
  if reply then
    match e.sender with
    | none => .error .noRequester
    | some to => .ok (some to)
  else .ok none

/-- The entry by which machine `m` hands a send of `msg` over link `l` to the commit. -/
def sendEntry (c : Cfg) (m l : Nat) (fan : Bool) (msg : Msg) : Entry :=
  { time := c.time, event := 0, payload := [], sender := some m, kind := .send l fan msg }

/-- Runs effects in order. Each reads the snapshot of `c` for other machines and time, and `own`
as the earlier effects left it; it writes only `own`, the entries it emits and its own timers. A
timer entry survives only if no later effect of the transition sets or cancels the same timer. -/
def runEffects {S : Sig} {me : Fin S.machines} (c : Cfg) (e : Entry) :
    List (Effect S me) → MState → Except Err (MState × Out)
  | [], own => .ok (own, [], [])
  | .set v rhs :: rest, own =>
    match rhs.eval (ctxOf c e own) with
    | .error err => .error err
    | .ok x => match Val.check ((S.vars me).get v) x with
      | .error err => .error err
      | .ok x =>
        if v.val < own.vars.length then
          runEffects c e rest { own with vars := own.vars.set v.val x }
        else .error .shape
  | .emit ev after pl :: rest, own =>
    if timeLimit ≤ c.time + after then .error .timeBound else
    match evalPayload (ctxOf c e own) pl with
    | .error err => .error err
    | .ok vs => match runEffects c e rest own with
      | .error err => .error err
      | .ok (st, outs, tn) =>
        .ok (st, { time := c.time + after, event := ev, payload := vs, sender := some me.val,
                   senderInc := some own.inc } :: outs, tn)
  | .timer n after ev pl :: rest, own =>
    match after.eval (ctxOf c e own) n with
    | .error err => .error err
    | .ok d =>
    if timeLimit ≤ c.time + d then .error .timeBound else
    match evalPayload (ctxOf c e own) pl with
    | .error err => .error err
    | .ok vs => match runEffects c e rest own with
      | .error err => .error err
      | .ok (st, outs, tn) =>
        let ent : Entry :=
          { time := c.time + d, event := ev, payload := vs, target := some me.val, timer := some n,
            inc := some own.inc }
        .ok (st, (if n ∈ tn then outs else ent :: outs), n :: tn)
  | .cancel n :: rest, own =>
    match runEffects c e rest own with
    | .error err => .error err
    | .ok (st, outs, tn) => .ok (st, outs, n :: tn)
  | .reply ev after pl :: rest, own =>
    if timeLimit ≤ c.time + after then .error .timeBound else
    match evalPayload (ctxOf c e own) pl with
    | .error err => .error err
    | .ok vs => match e.sender with
      | none => .error .noRequester
      | some to => match runEffects c e rest own with
        | .error err => .error err
        | .ok (st, outs, tn) =>
          .ok (st, { time := c.time + after, event := ev, payload := vs, target := some to,
                     sender := some me.val, inc := e.senderInc, senderInc := some own.inc } :: outs, tn)
  | .request res cls units ux kind thenEv refused demand site pl :: rest, own =>
    -- the units (computed ones evaluated) before the payload, as format 2 orders them
    match unitsOfE (ctxOf c e own) res units ux with
    | .error err => .error err
    | .ok n => match evalPayload (ctxOf c e own) pl with
      | .error err => .error err
      | .ok vs => match runEffects c e rest own with
        | .error err => .error err
        | .ok (st, outs, tn) =>
          .ok (st, opEntry c me.val (.req res cls n kind
            { thenEv, refused, payload := vs, demand, site }) :: outs, tn)
  | .release res cls units ux :: rest, own =>
    match unitsOfE (ctxOf c e own) res units ux with
    | .error err => .error err
    | .ok n => match runEffects c e rest own with
      | .error err => .error err
      | .ok (st, outs, tn) => .ok (st, opEntry c me.val (.release res cls n) :: outs, tn)
  | .send ev l fan rep size chk pl :: rest, own =>
    match sizeOfE (ctxOf c e own) ev chk size with
    | .error err => .error err
    | .ok sz => match evalPayload (ctxOf c e own) pl with
      | .error err => .error err
      | .ok vs => match replyTo rep e with
        | .error err => .error err
        | .ok tg => match runEffects c e rest own with
          | .error err => .error err
          | .ok (st, outs, tn) =>
            .ok (st, sendEntry c me.val l fan
              { event := ev, payload := vs, size := sz, target := tg, sender := some me.val } :: outs, tn)

/-- Fires winner `w` from its machine state `own`: the effects, then the move to `dst`. It reads
only `own` and the snapshot `c`. -/
def fireOne (sys : Sys) (c : Cfg) (e : Entry) (w : Winner sys) (own : MState) :
    Except Err (MState × Out) :=
  let t := (sys.trans w.mach).get w.idx
  match runEffects c e t.effects own with
  | .error err => .error err
  | .ok (st, out) => .ok ({ st with ctrl := t.dst.val }, out)

/-- Phase 2: the winners fire in list order, each from its machine as the list `ms` holds it, and
each writes its result back into `ms`. Other machines are read from the snapshot `c` only. What
each winner emits is returned as a block tagged with its machine. -/
def phase2 (sys : Sys) (c : Cfg) (e : Entry) :
    List (Winner sys) → List MState → Except Err (List MState × Emitted)
  | [], ms => .ok (ms, [])
  | w :: ws, ms =>
    match ms[w.mach.val]? with
    | none => .error .shape
    | some own =>
      match fireOne sys c e w own with
      | .error err => .error err
      | .ok (st, out) =>
        match phase2 sys c e ws (ms.set w.mach.val st) with
        | .error err => .error err
        | .ok (ms', outs) => .ok (ms', (w.mach.val, out) :: outs)

/-- `phase2` with the blocks so far, newest first: a tail call per winner, so a step whose entry
thousands of instances win does not grow the stack (claim `simultaneous-firings-bounded-stack`). -/
def phase2Go (sys : Sys) (c : Cfg) (e : Entry) :
    List (Winner sys) → List MState → Emitted → Except Err (List MState × Emitted)
  | [], ms, acc => .ok (ms, acc.reverse)
  | w :: ws, ms, acc =>
    match ms[w.mach.val]? with
    | none => .error .shape
    | some own =>
      match fireOne sys c e w own with
      | .error err => .error err
      | .ok (st, out) => phase2Go sys c e ws (ms.set w.mach.val st) ((w.mach.val, out) :: acc)

theorem phase2Go_eq (sys : Sys) (c : Cfg) (e : Entry) :
    ∀ (ws : List (Winner sys)) (ms : List MState) (acc : Emitted),
      phase2Go sys c e ws ms acc = (phase2 sys c e ws ms).map fun r => (r.1, acc.reverse ++ r.2)
  | [], ms, acc => by simp [phase2Go, phase2, Except.map]
  | w :: ws, ms, acc => by
    simp only [phase2Go, phase2]
    cases ms[w.mach.val]? with
    | none => rfl
    | some own =>
      simp only
      cases fireOne sys c e w own with
      | error err => rfl
      | ok p =>
        obtain ⟨st, out⟩ := p
        simp only
        rw [phase2Go_eq sys c e ws]
        cases phase2 sys c e ws (ms.set w.mach.val st) with
        | error err => rfl
        | ok r => simp [Except.map]

/-- Phase 2 as the scheduler runs it (`phase2Go`); equal to `phase2` by `phase2Fast_eq`. -/
def phase2Fast (sys : Sys) (c : Cfg) (e : Entry) (ws : List (Winner sys)) (ms : List MState) :
    Except Err (List MState × Emitted) :=
  phase2Go sys c e ws ms []

theorem phase2Fast_eq (sys : Sys) : phase2Fast sys = phase2 sys := by
  funext c e ws ms
  unfold phase2Fast
  rw [phase2Go_eq]
  cases phase2 sys c e ws ms <;> simp [Except.map]

/-- For contrast, the calculus's model of today's rule (format 1 and format 2): each winner reads
other machines from the configuration being written, `ms`, as earlier winners left it. It is not
linked to `Exegra.V2` by any theorem. -/
def phase2Next (sys : Sys) (c : Cfg) (e : Entry) :
    List (Winner sys) → List MState → Except Err (List MState × Emitted)
  | [], ms => .ok (ms, [])
  | w :: ws, ms =>
    match ms[w.mach.val]? with
    | none => .error .shape
    | some own =>
      match fireOne sys { c with machines := ms } e w own with
      | .error err => .error err
      | .ok (st, out) =>
        match phase2Next sys c e ws (ms.set w.mach.val st) with
        | .error err => .error err
        | .ok (ms', outs) => .ok (ms', (w.mach.val, out) :: outs)

/-- The list `[0, …, n - 1]` of `Fin n`: `List.finRange`, a loop, so that it is built in linear time
and constant stack for thousands of instances (claim `simultaneous-firings-bounded-stack`; the
structural recursion it replaced was deep and quadratic). Kernel evaluation still unfolds it, and
`finList_zero` and `finList_succ` give the equations of that recursion. -/
def finList (n : Nat) : List (Fin n) := List.finRange n

theorem finList_zero : finList 0 = [] := rfl

theorem finList_succ (n : Nat) : finList (n + 1) = ⟨0, Nat.succ_pos n⟩ :: (finList n).map Fin.succ := by
  unfold finList; rw [List.finRange_succ]; rfl

/-- The first transition of machine `m`, among the candidate indices `is`, that leaves `own`'s
control state on the delivered event, is a candidate (not `faultOnly`, or enabled by an active
fault), whose guard evaluates to `true` on the snapshot and that no active fault disables (format
2's `scan`, Format2.lean:1235-1258: the guard is evaluated before the disabling faults are
consulted). A guard that fails, or yields a non-Boolean, is an error. -/
def scan (sys : Sys) (act : List (Nat × Fault)) (c : Cfg) (e : Entry) (m : Fin sys.sig.machines)
    (own : MState) : List (Fin (sys.trans m).length) → Except Err (Option (Fin (sys.trans m).length))
  | [] => .ok none
  | i :: is =>
    let t := (sys.trans m).get i
    if t.src.val = own.ctrl ∧ t.event = e.event then
      if t.faultOnly && !(act.any fun p => p.2.targets? .enable m.val i.val e.time) then
        scan sys act c e m own is
      else
        match t.guard.eval (ctxOf c e own) with
        | .ok (.bool true) =>
          if act.any (fun p => p.2.targets? .disable m.val i.val e.time) then scan sys act c e m own is
          else .ok (some i)
        | .ok (.bool false) => scan sys act c e m own is
        | .ok _ => .error .sort
        | .error err => .error err
    else scan sys act c e m own is

/-- Phase 1 for machine `m`: its winning transition, if any, with guards on the snapshot. -/
def choose (sys : Sys) (act : List (Nat × Fault)) (c : Cfg) (e : Entry) (m : Fin sys.sig.machines) :
    Except Err (Option (Winner sys)) :=
  match at? c.machines m.val with
  | .error err => .error err
  | .ok own => match scan sys act c e m own (finList (sys.trans m).length) with
    | .error err => .error err
    | .ok none => .ok none
    | .ok (some i) => .ok (some { mach := m, idx := i })

/-- Phase 1 over the machines `ms`, in list order. -/
def winnersOf (sys : Sys) (act : List (Nat × Fault)) (c : Cfg) (e : Entry) :
    List (Fin sys.sig.machines) → Except Err (List (Winner sys))
  | [] => .ok []
  | m :: ms => match choose sys act c e m with
    | .error err => .error err
    | .ok w => match winnersOf sys act c e ms with
      | .error err => .error err
      | .ok ws => .ok (match w with | some w => w :: ws | none => ws)

/-- The machines an entry is delivered to, in index order: its target, or every machine, except
that of the group of each route decided for it only the machine the route picked. -/
def addressed (n : Nat) (e : Entry) : List (Fin n) :=
  (finList n).filter (fun m => e.target.all (· == m.val) &&
    (e.routes.getD []).all (fun r => !(r.1.contains m.val) || r.2 == m.val))

/-- Machine `m` is live in `ms` (a machine outside the list counts as live, so that reading it is
the error `shape`). -/
def liveAt (ms : List MState) (m : Nat) : Bool := (ms[m]?.map (·.live)).getD true

/-- Machine `m` is paused at time `t` by an acting `pause` fault (EX-3). -/
def pausedAt (act : List (Nat × Fault)) (m t : Nat) : Bool :=
  act.any fun p => p.2.kind == .pause && p.2.targets.any (·.1 == m) && p.2.actsAt t

/-- Entry `e` reaches machine `m` (EX-3): the machine is up, not paused, and the entry was not made
for an earlier incarnation of it (format 2: a down or stale target is dropped, a paused one
deferred). -/
def reachAt (act : List (Nat × Fault)) (ms : List MState) (e : Entry) (m : Nat) : Bool :=
  (ms[m]?.map fun x => x.up && e.inc.all (· == x.inc)).getD true && !pausedAt act m e.time

/-- `winnersOf` with the winners so far, newest first: a tail call per machine, so an entry
delivered to thousands of instances does not grow the stack (claim
`simultaneous-firings-bounded-stack`). Equal to `winnersOf` by `winnersGo_eq`. -/
def winnersGo (sys : Sys) (act : List (Nat × Fault)) (c : Cfg) (e : Entry) :
    List (Fin sys.sig.machines) → List (Winner sys) → Except Err (List (Winner sys))
  | [], acc => .ok acc.reverse
  | m :: ms, acc => match choose sys act c e m with
    | .error err => .error err
    | .ok w => winnersGo sys act c e ms (match w with | some w => w :: acc | none => acc)

theorem winnersGo_eq (sys : Sys) (act : List (Nat × Fault)) (c : Cfg) (e : Entry) :
    ∀ (ms : List (Fin sys.sig.machines)) (acc : List (Winner sys)),
      winnersGo sys act c e ms acc = (winnersOf sys act c e ms).map (acc.reverse ++ ·)
  | [], acc => by simp [winnersGo, winnersOf, Except.map]
  | m :: ms, acc => by
    simp only [winnersGo, winnersOf]
    cases choose sys act c e m with
    | error err => rfl
    | ok w =>
      simp only
      rw [winnersGo_eq sys act c e ms]
      cases winnersOf sys act c e ms with
      | error err => rfl
      | ok ws => cases w <;> simp [Except.map]

/-- The winners of a step, in machine-index order: of the addressed machines that are live and
that the entry reaches. -/
def winners (sys : Sys) (act : List (Nat × Fault)) (c : Cfg) (e : Entry) :
    Except Err (List (Winner sys)) :=
  winnersGo sys act c e ((addressed sys.sig.machines e).filter
    (fun m => liveAt c.machines m.val && reachAt act c.machines e m.val)) []

/-- The winners of an entry are `winnersOf` its addressed, live, reachable machines. -/
theorem winners_eq (sys : Sys) (act : List (Nat × Fault)) (c : Cfg) (e : Entry) :
    winners sys act c e = winnersOf sys act c e ((addressed sys.sig.machines e).filter
      (fun m => liveAt c.machines m.val && reachAt act c.machines e m.val)) := by
  unfold winners
  rw [winnersGo_eq]
  cases winnersOf sys act c e _ <;> simp [Except.map]

/-- The first acting pause fault on machine `m` at time `t`, with its index. -/
def pauseOf (act : List (Nat × Fault)) (m t : Nat) : Option (Nat × Fault) :=
  act.find? fun p => p.2.kind == .pause && p.2.targets.any (·.1 == m) && p.2.actsAt t

/-- The parts of entry `e` a pause defers (EX-3, format 2's `deferTo`): for each acting pause, in
fault order, of a machine the entry addresses that is live, up and not stale for it, a copy of the
entry targeted at that machine at the end of the pause's window. -/
def pauseCopies (act : List (Nat × Fault)) (ms : List MState) (n : Nat) (e : Entry) : List Entry :=
  act.filterMap fun p =>
    match p.2.targets with
    | [(m, _)] =>
      if p.2.kind == .pause && (pauseOf act m e.time).map (·.1) == some p.1 &&
          (addressed n e).any (·.val == m) then
        match ms[m]? with
        | some x =>
          if x.live && x.up && e.inc.all (· == x.inc) then
            let u := (p.2.window.bind (·.2)).getD 0
            some { e with time := if e.time ≤ u ∧ u < timeLimit then u else e.time, target := some m,
                          routes := none, inc := some x.inc }
          else none
        | none => none
      else none
    | _ => none

/-- The entries machine `m` emitted, or none. -/
def blockOf (m : Nat) : Emitted → List Entry
  | [] => []
  | (i, out) :: bs => if i = m then out.1 else blockOf m bs

/-- The emitted entries of a system of `n` machines in machine-index order, whatever the order of
the blocks. -/
def inMachineOrder (n : Nat) (bs : Emitted) : List Entry :=
  (List.range n).flatMap (fun m => blockOf m bs)

/-- The timers (machine, name) the winners set or cancelled. -/
def touchedOf (bs : Emitted) : List (Nat × Nat) :=
  bs.flatMap (fun b => b.2.2.map (fun n => (b.1, n)))

/-- A pending entry is the entry of one of the timers `ts`. -/
def isTimerOf (ts : List (Nat × Nat)) (x : Entry) : Bool :=
  match x.target, x.timer with
  | some m, some n => decide ((m, n) ∈ ts)
  | _, _ => false

/-- Inserts `e` before the first entry of `q` whose time is later than its own. On a queue sorted
by time this is the position format 2's `insertE` (Format2.lean:1022-1025) gives: after every entry
of no later time. -/
def insertByTime (q : List Entry) (e : Entry) : List Entry :=
  match q with
  | [] => [e]
  | x :: xs => if e.time < x.time then e :: x :: xs else x :: insertByTime xs e

/-- The configuration after a delivery from `c0` (time advanced, delivered entry removed) whose
phase 2 gave `r`: the machines phase 2 left, and the pending entries of the timers the winners set
or cancelled removed. The emitted entries are inserted by settling (`settleOut`), in machine-index
order and effect order with the sends (format 2 inserts them during phase 2, Format2.lean
`insertE`). -/
def Cfg.commit (_n : Nat) (c0 : Cfg) (ms : List MState) (bs : Emitted) : Cfg :=
  { c0 with machines := ms, pending := c0.pending.filter (fun x => !isTimerOf (touchedOf bs) x) }

/-- An event entry (not an operation or an entry of the world). -/
def Entry.isEvent (x : Entry) : Bool := x.kind == .event

/-- `c` with the emitted entries of `outs` inserted by time, in order. -/
def Cfg.putAll (c : Cfg) (outs : List Entry) : Cfg :=
  { c with pending := (outs.filter Entry.isEvent).foldl insertByTime c.pending }

/-- The commit with the emitted entries inserted: what a delivery of a system without resources or
links leaves (`settleOut_nil`). -/
def Cfg.commitE (n : Nat) (c0 : Cfg) (ms : List MState) (bs : Emitted) : Cfg :=
  (c0.commit n ms bs).putAll (inMachineOrder n bs)

def afterPhase2 (sys : Sys) (c0 : Cfg) : Except Err (List MState × Emitted) → Except Err Cfg
  | .error err => .error err
  | .ok (ms, bs) => .ok (c0.commit sys.sig.machines ms bs)

/-- `c` with entry `x` inserted into its pending list by time. -/
def Cfg.enq (c : Cfg) (x : Entry) : Cfg := { c with pending := insertByTime c.pending x }

/-- The number of earlier delivery attempts of event `ev`. -/
def Cfg.attemptsOf (c : Cfg) (ev : Nat) : Nat := c.attempts.getD ev 0

/-- `l` with element `i` set to `v`, padded with zeros. -/
def setAt (l : List Nat) (i v : Nat) : List Nat :=
  if i < l.length then l.set i v else l ++ List.replicate (i - l.length) 0 ++ [v]

/-- The attempt counts after one more attempt of event `ev`: advanced, unless the count has
reached the cap (`Cfg.attCap`), where it stays. -/
def Cfg.bumpAttempts (c : Cfg) (ev : Nat) : List Nat :=
  match c.attCap with
  | none => setAt c.attempts ev (c.attemptsOf ev + 1)
  | some k => if c.attemptsOf ev < k then setAt c.attempts ev (c.attemptsOf ev + 1) else c.attempts

/-- `c` with the entry `e` at index `k` taken for delivery: the time advanced to the entry's, the
entry removed, the attempt count of its event advanced. -/
def Cfg.pop (c : Cfg) (k : Nat) (e : Entry) : Cfg :=
  { c with time := e.time, pending := c.pending.eraseIdx k,
           attempts := c.bumpAttempts e.event }

/-- An operation on an instance (EX-3): the crash edge of fault `f`, which stops the machines `ms`
(each that is live and up: down, incarnation raised, its timers removed, its restart queued after
`restart`) and broadcasts `notify` when it stopped one; or the restart of machine `m` crashed into
incarnation `inc`, which comes back up as `init` (format 2's `crashStep` and `restartStep`). -/
inductive IOp where
  | crash (f : Nat) (ms : List Nat) (restart : Option Nat) (notify : Option (Nat × List (Nat × Val)))
  | restart (m inc : Nat) (init : MState)

/-- Stop machine `m` for crash fault `fi` (EX-3), when it is live and up: down, incarnation raised,
its timers removed, its restart queued `restart` later. The flag says whether it stopped. -/
def Cfg.crashOne (c : Cfg) (fi m : Nat) (restart : Option Nat) : Except Err (Cfg × Bool) :=
  match c.machines[m]? with
  | some x =>
    if x.live && x.up then
      let c1 : Cfg := { c with machines := c.machines.set m { x with up := false, inc := x.inc + 1 },
                               pending := c.pending.filter (fun y => !(y.target == some m && y.timer.isSome)) }
      match restart with
      | none => .ok (c1, true)
      | some d =>
        if timeLimit ≤ c.time + d then .error .timeBound
        else .ok (c1.enq { time := c.time + d, event := 0, payload := [], target := some m,
                           kind := .restart fi (x.inc + 1) }, true)
    else .ok (c, false)
  | none => .ok (c, false)

/-- Stop the machines `ms` in order; the flag says whether one stopped. -/
def Cfg.crashAll (c : Cfg) (fi : Nat) (restart : Option Nat) : List Nat → Bool → Except Err (Cfg × Bool)
  | [], any => .ok (c, any)
  | m :: ms, any => match c.crashOne fi m restart with
    | .error err => .error err
    | .ok (c', b) => c'.crashAll fi restart ms (any || b)

/-- An operation on an instance, applied to the configuration. -/
def Cfg.instOp (c : Cfg) : IOp → Except Err Cfg
  | .crash fi ms r n => match c.crashAll fi r ms false with
    | .error err => .error err
    | .ok (c1, any) => match n with
      | some (ev, pl) => if any then .ok (c1.enq { time := c.time, event := ev, payload := pl }) else .ok c1
      | none => .ok c1
  | .restart m k init => match c.machines[m]? with
    | some x =>
      if !x.up && x.inc == k then .ok { c with machines := c.machines.set m { init with inc := x.inc, up := true } }
      else .ok c
    | none => .ok c

def varsFitb : List Ty → List Val → Bool
  | [], [] => true
  | τ :: ts, v :: vs => v.fits τ && varsFitb ts vs
  | _, _ => false

/-- The instances of a group: its live machines, in group order. -/
def instsOf (ms : List MState) (g : List Nat) : List Nat :=
  g.filter (fun m => (ms[m]?.map (·.live)).getD false)

/-- Queue `(l, k)` of world `w` (empty when it has none). -/
def World.lq (w : World) (l : Nat) (k : Option Nat) : LQ :=
  ((w.links.find? (·.1 == (l, k))).map (·.2)).getD {}

/-- `w` with queue `(l, k)` set to `q` (appended when it has none, format 2's `setLQueue`). -/
def World.setLq (w : World) (l : Nat) (k : Option Nat) (q : LQ) : World :=
  if w.links.any (·.1 == (l, k)) then
    { w with links := w.links.map fun p => if p.1 == (l, k) then ((l, k), q) else p }
  else { w with links := w.links ++ [((l, k), q)] }

/-- The delivery entry of message `m` at `t`. -/
def propEntry (t : Nat) (m : Msg) : Entry :=
  { time := t, event := m.event, payload := m.payload, target := m.target, sender := m.sender }

end Exegra.Core.Behav
