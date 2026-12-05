import Exegra.Core.Behav.Routes

/-! Labels, the declarative step relation, the transition system, and the decidable well-formedness check of the behaviour calculus. -/

namespace Exegra.Core.Behav

/-! ### Labels and the declarative step relation -/

/-- A label of a step: the delivered entry, identified by itself (so by something that does not
change when other entries are inserted or removed), and the draws of the step, one per sampled
delay of the system (`Sys.samples`), in order. -/
structure Label where
  entry : Entry
  draws : List Nat := []
  /-- The world draws of the step: one per hole of its settling (`holesOf`), in order. -/
  wdraws : List Nat := []
  deriving DecidableEq, Repr

/-- The draws are one per sampled delay, each in the support of its distribution. -/
def DrawsOk (sys : Sys) (ds : List Nat) : Prop :=
  ds.length = sys.dists.length ∧ ∀ p ∈ ds.zip sys.dists, p.1 ∈ p.2.support

instance (sys : Sys) (ds : List Nat) : Decidable (DrawsOk sys ds) :=
  decidable_of_iff (ds.length = sys.dists.length ∧ ∀ p ∈ ds.zip sys.dists, p.2.supportMem p.1 = true)
    (by simp only [DrawsOk, Dist.supportMem_iff])

/-- The entry `e` may be delivered from `c`: it is pending, of minimal time, and not after
`stopAt`. -/
def Ready (sys : Sys) (c : Cfg) (e : Entry) : Prop :=
  e ∈ c.pending ∧ (∀ x ∈ c.pending, e.time ≤ x.time) ∧ ∀ s ∈ sys.stopAt, e.time ≤ s

/-- `c` with the entry `e` taken for delivery: the time advanced to the entry's, its first
occurrence removed, the attempt count of its event advanced. -/
def Cfg.popE (c : Cfg) (e : Entry) : Cfg :=
  { c with time := e.time, pending := c.pending.erase e,
           attempts := c.bumpAttempts e.event }

/-- `c` with the entry `e` taken for delivery, and the parts of its routed form `e1` that pauses
defer queued. -/
def Cfg.popEP (c : Cfg) (act : List (Nat × Fault)) (n : Nat) (e e1 : Entry) : Cfg :=
  (c.popE e).putAll (pauseCopies act c.machines n e1)

/-- The first active `duplicate` fault that acts on attempt `att` of `e` and has not acted on it
yet, if any. -/
def dupFault (act : List (Nat × Fault)) (e : Entry) (att : Nat) : Option (Nat × Fault) :=
  act.find? (fun p => p.2.hits [.duplicate] e.event att e.time && !(e.done.contains p.1))

/-- The first active `delay` or `retry` fault that acts on attempt `att` of `e` and has not
delayed it yet, if any. -/
def delayFault (act : List (Nat × Fault)) (e : Entry) (att : Nat) : Option (Nat × Fault) :=
  act.find? (fun p => p.2.hits [.delay, .retry] e.event att e.time && !(e.done.contains p.1))

/-- A drop fault acts on the attempt. -/
def dropHit (act : List (Nat × Fault)) (e : Entry) (att : Nat) : Prop :=
  act.any (fun p => p.2.hits [.drop, .lose] e.event att e.time) = true

/-- After a committed delivery, the copy the first active `duplicate` fault queues (or none). -/
inductive Dup (act : List (Nat × Fault)) (e : Entry) (att : Nat) (c' : Cfg) : Cfg → Prop
  | none : dupFault act e att = none → Dup act e att c' c'
  | some {i : Nat} {f : Fault} {cp : Entry} : dupFault act e att = some (i, f) →
      later e i f.by_ = .ok cp → Dup act e att c' (c'.enq cp)

/-- A delivery of `e` with world draws `ds` fails: phase 1 or phase 2 fails (and the step takes no
world draws), the settling of the world fails, or the copy a `duplicate` fault queues fails. -/
inductive Fails (sys : Sys) (act : List (Nat × Fault)) (c0 : Cfg) (e : Entry) (att : Nat) (ds : List Nat) : Prop
  | winners {err : Err} : ds = [] → winners sys act c0 e = .error err → Fails sys act c0 e att ds
  | phase2 {ws : List (Winner sys)} {err : Err} : ds = [] → winners sys act c0 e = .ok ws →
      phase2 sys c0 e ws c0.machines = .error err → Fails sys act c0 e att ds
  | settle {ws : List (Winner sys)} {ms : List MState} {bs : Emitted} {w : World} {acts : List Act}
      {err : Err} : winners sys act c0 e = .ok ws → phase2 sys c0 e ws c0.machines = .ok (ms, bs) →
      settleOut sys (c0.commit sys.sig.machines ms bs).time (c0.commit sys.sig.machines ms bs).machines (inMachineOrder sys.sig.machines bs)
        (c0.commit sys.sig.machines ms bs).world = (w, acts) →
      DrawsFit ds (holesOf acts) →
      fill { c0.commit sys.sig.machines ms bs with world := w } acts ds = .error err → Fails sys act c0 e att ds
  | dup {ws : List (Winner sys)} {ms : List MState} {bs : Emitted} {w : World} {acts : List Act}
      {c2 : Cfg} {i : Nat} {f : Fault} {err : Err} : winners sys act c0 e = .ok ws →
      phase2 sys c0 e ws c0.machines = .ok (ms, bs) →
      settleOut sys (c0.commit sys.sig.machines ms bs).time (c0.commit sys.sig.machines ms bs).machines (inMachineOrder sys.sig.machines bs)
        (c0.commit sys.sig.machines ms bs).world = (w, acts) →
      DrawsFit ds (holesOf acts) →
      fill { c0.commit sys.sig.machines ms bs with world := w } acts ds = .ok c2 →
      dupFault act e att = some (i, f) → later e i f.by_ = .error err → Fails sys act c0 e att ds

/-- **The step relation of the calculus**, stated without the executable delivery. A step delivers
the entry `l.entry`, which has minimal time among the pending entries and is not after `stopAt`,
with draws `l.draws` in the supports of the distributions. For an event entry, the faults of the
mask then act on the attempt in the order format 2 gives them, and a delivery commits phase 2's
result and settles the world, with world draws `l.wdraws` that fit the holes of the settling
(`DrawsFit`: one per hole, each in the support of its demand). An entry of the world takes the
world's step (`worldStep`), with world draws that fit its holes (an `op` entry, which is never
pending, would be taken with no effect). Evaluation (phase 1 and phase 2)
is the calculus's own `winners` and `phase2` on the system with the draws substituted. **This is
the boundary of the independence**: `Step` does not mention the executable `deliver`, but guard and
effect evaluation, winner selection, the commit and settling are the functions `deliver` also uses,
so `deliver_iff_step` checks the scheduling, faults, draws and queue handling against a second
statement, not the evaluation. -/
inductive Step (sys : Sys) (mask : List Bool) (c : Cfg) : Label → State → Prop
  | drop {l : Label} {c1 : Cfg} {e1 : Entry} : DrawsOk sys l.draws → Ready sys c l.entry →
      l.entry.kind = .event → routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.ok (c1, e1, [])) → l.wdraws.drop (sys.nR c l.entry) = [] →
      dropHit (sys.active mask) e1 (c1.attemptsOf e1.event + 1) →
      Step sys mask c l (.run mask (c1.popE l.entry))
  | delay {l : Label} {c1 : Cfg} {e1 : Entry} {i : Nat} {f : Fault} {cp : Entry} :
      DrawsOk sys l.draws → Ready sys c l.entry →
      l.entry.kind = .event → routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.ok (c1, e1, [])) → l.wdraws.drop (sys.nR c l.entry) = [] →
      ¬ dropHit (sys.active mask) e1 (c1.attemptsOf e1.event + 1) →
      delayFault (sys.active mask) e1 (c1.attemptsOf e1.event + 1) = some (i, f) →
      later e1 i f.by_ = .ok cp →
      Step sys mask c l (.run mask ((c1.popE l.entry).enq cp))
  | delayTimeErr {l : Label} {c1 : Cfg} {e1 : Entry} {i : Nat} {f : Fault} {err : Err} :
      DrawsOk sys l.draws → Ready sys c l.entry →
      l.entry.kind = .event → routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.ok (c1, e1, [])) → l.wdraws.drop (sys.nR c l.entry) = [] →
      ¬ dropHit (sys.active mask) e1 (c1.attemptsOf e1.event + 1) →
      delayFault (sys.active mask) e1 (c1.attemptsOf e1.event + 1) = some (i, f) →
      later e1 i f.by_ = .error err →
      Step sys mask c l (.err mask c)
  | deliverOk {l : Label} {c1 : Cfg} {e1 : Entry} {ws : List (Winner (sys.resolve l.draws))}
      {ms : List MState} {bs : Emitted} {w : World} {acts : List Act} {c2 c'' : Cfg} : DrawsOk sys l.draws →
      Ready sys c l.entry → l.entry.kind = .event →
      routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.ok (c1, e1, [])) →
      ¬ dropHit (sys.active mask) e1 (c1.attemptsOf e1.event + 1) →
      delayFault (sys.active mask) e1 (c1.attemptsOf e1.event + 1) = none →
      winners (sys.resolve l.draws) (sys.active mask) (c1.popEP (sys.active mask) sys.sig.machines l.entry e1) e1 = .ok ws →
      phase2 (sys.resolve l.draws) (c1.popEP (sys.active mask) sys.sig.machines l.entry e1) e1 ws c1.machines = .ok (ms, bs) →
      settleOut sys ((c1.popEP (sys.active mask) sys.sig.machines l.entry e1).commit sys.sig.machines ms bs).time ((c1.popEP (sys.active mask) sys.sig.machines l.entry e1).commit sys.sig.machines ms bs).machines (inMachineOrder sys.sig.machines bs)
        ((c1.popEP (sys.active mask) sys.sig.machines l.entry e1).commit sys.sig.machines ms bs).world = (w, acts) →
      DrawsFit (l.wdraws.drop (sys.nR c l.entry)) (holesOf acts) →
      fill { (c1.popEP (sys.active mask) sys.sig.machines l.entry e1).commit sys.sig.machines ms bs with world := w } acts (l.wdraws.drop (sys.nR c l.entry)) = .ok c2 →
      Dup (sys.active mask) e1 (c1.attemptsOf e1.event + 1) c2 c'' →
      Step sys mask c l (.run mask c'')
  | deliverErr {l : Label} {c1 : Cfg} {e1 : Entry} : DrawsOk sys l.draws →
      Ready sys c l.entry → l.entry.kind = .event →
      routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.ok (c1, e1, [])) →
      ¬ dropHit (sys.active mask) e1 (c1.attemptsOf e1.event + 1) →
      delayFault (sys.active mask) e1 (c1.attemptsOf e1.event + 1) = none →
      Fails (sys.resolve l.draws) (sys.active mask) (c1.popEP (sys.active mask) sys.sig.machines l.entry e1) e1
        (c1.attemptsOf e1.event + 1) (l.wdraws.drop (sys.nR c l.entry)) →
      Step sys mask c l (.err mask c)
  | routeErr {l : Label} {err : Err} : DrawsOk sys l.draws → Ready sys c l.entry → l.entry.kind = .event →
      routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.error (err, [])) →
      l.wdraws.drop (sys.nR c l.entry) = [] →
      Step sys mask c l (.err mask c)
  | worldOk {l : Label} {w : World} {acts : List Act} {c2 : Cfg} : DrawsOk sys l.draws →
      Ready sys c l.entry → l.entry.kind ≠ .event →
      worldStep sys (c.popW l.entry) l.entry = (w, acts) → DrawsFit l.wdraws (holesOf acts) →
      fill { c.popW l.entry with world := w } acts l.wdraws = .ok c2 →
      Step sys mask c l (.run mask c2)
  | worldErr {l : Label} {w : World} {acts : List Act} {err : Err} : DrawsOk sys l.draws →
      Ready sys c l.entry → l.entry.kind ≠ .event →
      worldStep sys (c.popW l.entry) l.entry = (w, acts) → DrawsFit l.wdraws (holesOf acts) →
      fill { c.popW l.entry with world := w } acts l.wdraws = .error err →
      Step sys mask c l (.err mask c)

/-- The delivery of a label: `none` when the draws are not in the supports or the entry is not
pending, minimal and not after `stopAt`; otherwise the executable delivery of the entry in the
system with the draws substituted. -/
def deliver (sys : Sys) (mask : List Bool) (c : Cfg) (l : Label) : Option (Except Err Cfg) :=
  if DrawsOk sys l.draws then
    match c.pending.idxOf? l.entry with
    | none => none
    | some k => deliverAt (sys.resolve l.draws) mask c k l.wdraws
  else none

/-- The transition system of a system: an initial state per fault mask (all-or-nothing per fault:
the mask is chosen once and kept; format 2's run is the all-true mask over the scenario's faults);
a step is `Step`. The error state has no successor. -/
def Sys.lts (sys : Sys) : LTS State Label where
  init s := ∃ mask, mask.length = sys.faults.length ∧ s = .run mask (sys.initCfg mask)
  step s l t := match s with
    | .run mask c => Step sys mask c l t
    | .err _ _ => False

/-! ### The well-formedness check and the parallel reading of phase 2 -/

/-- The edges of a resource fault's window are below `2^53`. -/
def Fault.edgesBelow (f : Fault) : Bool :=
  !f.kind.isRes || match f.window with
    | none => true
    | some (a, u) => decide (a < timeLimit) && u.all (fun u => decide (u < timeLimit))

/-- A well-typed delay: a computed one has a sort. -/
def Delay.wt {S : Sig} {me : Fin S.machines} : Delay S me → Bool
  | .fixed _ => true
  | .expr x _ => x.ty?.isSome

/-- A well-typed effect: the right-hand side of a `set` has the sort of the variable (ranges
aside: a value out of the variable's range is `overflow`, not `sort`); every payload expression
has a sort. -/
def Effect.wt {S : Sig} {me : Fin S.machines} : Effect S me → Bool
  | .set v rhs => match rhs.ty? with
    | some υ => υ.comparable ((S.vars me).get v)
    | none => false
  | .emit _ _ pl => pl.all (fun p => p.2.ty?.isSome)
  | .timer _ d _ pl => d.wt && pl.all (fun p => p.2.ty?.isSome)
  | .cancel _ => true
  | .reply _ _ pl => pl.all (fun p => p.2.ty?.isSome)
  | .request _ _ _ ux _ _ _ _ _ pl => ux.all (fun x => x.ty?.isSome) && pl.all (fun p => p.2.ty?.isSome)
  | .release _ _ _ ux => ux.all (fun x => x.ty?.isSome)
  | .send _ _ _ _ sz _ pl => sz.all (fun x => x.ty?.isSome) && pl.all (fun p => p.2.ty?.isSome)

/-- A well-typed transition: a Boolean guard and well-typed effects. -/
def Trans.wt {S : Sig} {me : Fin S.machines} (t : Trans S me) : Bool :=
  t.guard.ty? == some .bool && t.effects.all Effect.wt

def Sig.shapedb (S : Sig) (ms : List MState) : Bool :=
  decide (ms.length = S.machines) &&
    (finList S.machines).all (fun m => match ms[m.val]? with
      | some x => decide (x.ctrl < (S.states m).length) && varsFitb (S.vars m) x.vars
      | none => false)

/-- The well-formedness check of a system, decidable: the initial configuration has the shape of
the signature, starts at time 0 with a time-sorted queue of entries below `2^53`, injected entries
are below `2^53`, and every transition is well-typed. -/
def Sys.wfCore (sys : Sys) : Bool :=
  sys.sig.shapedb sys.init.machines && sys.init.time == 0 &&
  sys.init.pending.all (fun x => decide (x.time < timeLimit)) &&
  sys.faults.all (fun f => decide (f.at_ < timeLimit) && f.edgesBelow) &&
  decide (sys.init.pending.Pairwise (fun a b => a.time ≤ b.time)) &&
  (finList sys.sig.machines).all (fun m => (sys.trans m).all Trans.wt)

/-- The well-formedness check: the core check and every sampled distribution has a value to draw
(an empty choice, `uniform` with `hi < lo` and an empty table are refused). -/
def Sys.wf (sys : Sys) : Bool := sys.wfCore && sys.dists.all Dist.wf

/-- A well-formed system (`Sys.wf` holds). -/
def Sys.WF (sys : Sys) : Prop := sys.wf = true

theorem WF.core {sys : Sys} (h : sys.WF) : sys.wfCore = true := by
  simp only [Sys.WF, Sys.wf, Bool.and_eq_true] at h; exact h.1

theorem WF.dists {sys : Sys} (h : sys.WF) : ∀ d ∈ sys.dists, d.wf = true := by
  simp only [Sys.WF, Sys.wf, Bool.and_eq_true, List.all_eq_true] at h; exact h.2

instance (sys : Sys) : Decidable sys.WF := inferInstanceAs (Decidable (sys.wf = true))

/-- The parallel reading of phase 2. -/
def parUpd (sys : Sys) (c : Cfg) (e : Entry) (ms : List MState) (w : Winner sys) : Option (Nat × MState) :=
  (ms[w.mach.val]?).bind fun o => ((fireOne sys c e w o).toOption).map (fun r => (w.mach.val, r.1))

end Exegra.Core.Behav
