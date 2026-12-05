import Exegra.V2.B.Step

/-!
The calculus run: the initial bookkeeping and the fold of `Exec.step` with `stepRec` (`loopB`).
Reuses the legacy `arrive` (`V2/Interp.lean`).
-/

namespace Exegra.V2.B

open Exegra

/-! ### The run -/

/-- The bookkeeping of the initial queue: the scenario's steps, then the active `inject` faults,
each inserted by time, as `initialConf` (Format2.lean:2358-2376) and `Sys.initCfg` insert them. -/
def initPairs (I : Info) (sys : Core.Behav.Sys) (mask : List Bool) : List (CEntry × PMeta) × Nat :=
  let i := I.input
  let steps := (sys.init.pending.length, ())
  let _ := steps
  let stepPairs := (i.scenario.steps.zipIdx).filterMap fun (st, k) =>
    match (Elab.payloadOf st.payload "").toOption with
    | none => none
    | some pl =>
      let target := st.target.map fun (bn, v) => ({ behavior := bn, inst := v, incarnation := 0 } : Addr)
      let tgt : Option Nat := st.target.map fun (bn, v) =>
        match I.behs.findIdx? (·.id == bn), v with
        | some j, .num x => match Num.safeInteger? x with
          | some n => if n < 0 then I.lay.length else Elab.machineOf I.behs j n.toNat
          | none => I.lay.length
        | _, _ => I.lay.length
      some (({ time := st.time, event := Elab.evIdx i st.event, payload := pl, target := tgt } : CEntry),
            ({ seq := k, sched := st.time, src := .scenario k, target } : PMeta))
  let q := stepPairs.foldl insertP []
  let n0 := i.scenario.steps.length
  let act := sys.active mask
  let (q, n) := act.foldl (fun (q, n) (p : Nat × Core.Behav.Fault) =>
    if p.2.kind = .inject then
      let fid := (I.env.faults[p.1]?.map (·.id)).getD ""
      (insertP q ({ time := p.2.at_, event := p.2.event, payload := p.2.payload },
                  { seq := n, sched := p.2.at_, src := .fault fid }), n + 1)
    else (q, n)) (q, n0)
  -- the edges of the windowed resource faults, in fault order: the start, then the end
  let (q, n) := act.foldl (fun (q, n) (p : Nat × Core.Behav.Fault) =>
    let fid := (I.env.faults[p.1]?.map (·.id)).getD ""
    let edge (k t : Nat) (on : Bool) : CEntry × PMeta :=
      (Core.Behav.edgeEntry p.1 t on, { seq := k, sched := t, src := .fault fid, kind := .faultEdge fid on })
    if sys.edgeOk p.2 then
      match p.2.window with
      | some (a, some u) => (insertP (insertP q (edge n a true)) (edge (n + 1) u false), n + 2)
      | some (a, none) => (insertP q (edge n a true), n + 1)
      | none => (q, n)
    else if p.2.kind == .crash then
      (insertP q (Core.Behav.edgeEntry p.1 p.2.at_ true, { seq := n, sched := p.2.at_, src := .fault fid, kind := .crash fid }), n + 1)
    else (q, n)) (q, n)
  (q, n)

/-- A run of the calculus scheduler with its bookkeeping, keeping its steps in `kept` (as `RunS`: the
definition keeps every record, newest first; a run whose output is metrics only folds them). -/
structure RunB (σ : Type) where
  state : Core.Behav.State
  book : Book
  metas : List PMeta
  seq : Nat
  kept : σ
  /-- The number of steps taken. -/
  count : Nat := 0
  outcome : Outcome2
  /-- Format 2's id (sequence number) of each calculus request. -/
  rs : List (Nat × Nat) := []
  /-- The keyed instances created, in creation order, and format 2's route counters. -/
  created : List Nat := []
  rcs : List (String × Nat) := []
  /-- The message ids on the link queues. -/
  lq : LQIds := []

def blankB (I : Info) (index : Nat) (head : Entry) (kind : Kind2) (config : Conf) : Step2 :=
  { index, time := head.time, kind, head, fired := [], ignored := [], faults := [], responsible := [],
    resources := [], draws := [], config, error := none }

/-- The head of a configuration with its bookkeeping, as a format-2 entry. -/
def headOf (I : Info) (c : Core.Behav.Cfg) (metas : List PMeta) : Entry :=
  match c.pending, metas with
  | e :: _, mt :: _ => toEntry I e mt
  | _, _ => default

/-- The record of a failed step. -/
def failRec (I : Info) (sys : Core.Behav.Sys) (mask : List Bool) (c : Core.Behav.Cfg) (r : RunB σ) : Step2 :=
  let taken := r.count
  let (kind, msg, h) := match stepRec I sys mask c r.metas r.seq taken r.book none r.rs r.created r.rcs r.lq with
    | .fail k msg h => (k, msg, h)
    | .ok _ => (.deliver, "internal: the calculus step failed where its record did not", none)
  let head := h.getD (headOf I c r.metas)
  { blankB I taken head kind (toConf I c r.metas r.book r.rs r.created r.rcs r.lq) with
      responsible := [head.event].filter (· != ""), error := some msg }

/-- The record of a committed step and the run's bookkeeping after it, or the record of an internal
error when the recorded step does not arrive at the configuration `Exec.step` committed. -/
def commitRec (I : Info) (sys : Core.Behav.Sys) (mask : List Bool) (c : Core.Behav.Cfg) (r : RunB σ)
    (s' : Core.Behav.State) :
    Except Step2 (Step2 × Book × List PMeta × Nat × List (Nat × Nat) × List Nat × List (String × Nat) × LQIds) :=
  let taken := r.count
  let head := headOf I c r.metas
  let internal (msg : String) : Step2 :=
    { blankB I taken head .deliver (toConf I c r.metas r.book r.rs r.created r.rcs r.lq) with error := some msg }
  match stepRec I sys mask c r.metas r.seq taken r.book s'.cfg r.rs r.created r.rcs r.lq, s' with
  | .ok o, .run _ c' =>
    if o.pairs.map (·.1) != c'.pending then .error (internal "internal: the recorded queue differs from the calculus step")
    else
      let metas := o.pairs.map (·.2)
      .ok ({ blankB I taken (o.head.getD head) o.kind (toConf I c' metas o.book o.rs o.created o.rcs o.lq) with
              fired := o.fired, ignored := o.ignored, faults := o.faults, responsible := o.responsible,
              draws := o.draws, resources := o.resources, links := o.links }, o.book, metas, o.seq, o.rs, o.created,
              o.rcs, o.lq)
  | _, _ => .error (internal "internal: the calculus step committed where its record failed")

/-- One step of the run: `Exec.step` decides the next state; `stepRec` records it, and the record is
given to `push`. -/
def advanceB (push : σ → Step2 → σ) (I : Info) (sys : Core.Behav.Sys) (bound : Nat) (r : RunB σ) : RunB σ :=
  match r.state with
  | .err _ _ => { r with outcome := .error }
  | .run mask c =>
    match Core.Behav.Exec.step sys r.state r.book with
    | .idle => { r with outcome := .quiescent }
    | .stopped => { r with outcome := .stopped }
    | .failed _ => { r with kept := push r.kept (failRec I sys mask c r), count := r.count + 1, outcome := .error }
    | .committed _ s' _ =>
      match commitRec I sys mask c r s' with
      | .ok (rec_, book, metas, seq, rs, created, rcs, lq) =>
        { state := s', book, metas, seq, rs, created, rcs, lq, kept := push r.kept rec_, count := r.count + 1,
          outcome := if s'.cfg.pending.isEmpty then .quiescent
            else if r.count + 1 ≥ bound then .stepLimit else .running }
      | .error rec_ => { r with kept := push r.kept rec_, count := r.count + 1, outcome := .error }

def loopB (push : σ → Step2 → σ) (I : Info) (sys : Core.Behav.Sys) (bound : Nat) : Nat → RunB σ → RunB σ
  | 0, r => r
  | fuel + 1, r => if r.outcome = .running then loopB push I sys bound fuel (advanceB push I sys bound r) else r

/-- One advance either takes no step and stops, or takes one step, and runs on only below the bound. -/
theorem advanceB_len (push : σ → Step2 → σ) (I : Info) (sys : Core.Behav.Sys) (bound : Nat) (r : RunB σ) :
    ((advanceB push I sys bound r).count = r.count ∧ (advanceB push I sys bound r).outcome ≠ .running) ∨
    ((advanceB push I sys bound r).count = r.count + 1 ∧
      ((advanceB push I sys bound r).outcome = .running → r.count + 1 < bound)) := by
  unfold advanceB
  split
  · left; simp
  · split
    · left; simp
    · left; simp
    · right; simp
    · split
      · right
        simp only [true_and]
        intro h
        split at h
        · cases h
        · split at h
          · cases h
          · omega
      · right; simp

/-- **The run stops within the bound**: from a run whose steps are below the bound while it runs,
`loopB` with `fuel` advances ends with an outcome other than `running` and at most `bound` steps,
when `fuel` advances suffice to reach the bound. -/
theorem loopB_stops (push : σ → Step2 → σ) (I : Info) (sys : Core.Behav.Sys) (bound : Nat) : (fuel : Nat) → (r : RunB σ) →
    r.count ≤ bound → (r.outcome = .running → r.count < bound) →
    (r.outcome = .running → bound ≤ r.count + fuel) →
    (loopB push I sys bound fuel r).outcome ≠ .running ∧ (loopB push I sys bound fuel r).count ≤ bound
  | 0, r, hl, hrun, hfuel => by
    simp only [loopB]
    refine ⟨fun h => ?_, hl⟩
    have := hrun h; have := hfuel h; omega
  | fuel + 1, r, hl, hrun, hfuel => by
    simp only [loopB]
    split
    · rename_i hr
      have hlt := hrun hr
      apply loopB_stops push I sys bound fuel
      · rcases advanceB_len push I sys bound r with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · intro h'
        rcases advanceB_len push I sys bound r with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact absurd h' h2
        · have := h2 h'; omega
      · intro h'
        rcases advanceB_len push I sys bound r with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact absurd h' h2
        · have := hfuel hr; omega
    · rename_i hr
      exact ⟨hr, hl⟩

/-- The run with its kept steps mapped by `f`. -/
def RunB.mapKept (f : σ → τ) (r : RunB σ) : RunB τ :=
  { state := r.state, book := r.book, metas := r.metas, seq := r.seq, kept := f r.kept, count := r.count,
    outcome := r.outcome, rs := r.rs, created := r.created, rcs := r.rcs, lq := r.lq }

theorem failRec_mapKept (f : σ → τ) (I : Info) (sys : Core.Behav.Sys) (mask : List Bool) (c : Core.Behav.Cfg)
    (r : RunB σ) : failRec I sys mask c (r.mapKept f) = failRec I sys mask c r := rfl

theorem commitRec_mapKept (f : σ → τ) (I : Info) (sys : Core.Behav.Sys) (mask : List Bool) (c : Core.Behav.Cfg)
    (r : RunB σ) (s' : Core.Behav.State) : commitRec I sys mask c (r.mapKept f) s' = commitRec I sys mask c r s' := rfl

/-- What a run keeps does not change how it runs (as `advance_mapKept`). -/
theorem advanceB_mapKept {σ τ : Type} (push₁ : σ → Step2 → σ) (push₂ : τ → Step2 → τ) (f : σ → τ)
    (hf : ∀ k st, f (push₁ k st) = push₂ (f k) st) (I : Info) (sys : Core.Behav.Sys) (bound : Nat) (r : RunB σ) :
    advanceB push₂ I sys bound (r.mapKept f) = (advanceB push₁ I sys bound r).mapKept f := by
  unfold advanceB
  rw [show (r.mapKept f).state = r.state from rfl, show (r.mapKept f).book = r.book from rfl]
  split
  · rfl
  · split
    · rfl
    · rfl
    · rw [failRec_mapKept]; simp only [RunB.mapKept, hf]
    · rw [commitRec_mapKept]
      split
      · simp only [RunB.mapKept, hf]; rfl
      · simp only [RunB.mapKept, hf]

theorem loopB_mapKept {σ τ : Type} (push₁ : σ → Step2 → σ) (push₂ : τ → Step2 → τ) (f : σ → τ)
    (hf : ∀ k st, f (push₁ k st) = push₂ (f k) st) (I : Info) (sys : Core.Behav.Sys) (bound : Nat) :
    ∀ (fuel : Nat) (r : RunB σ),
      loopB push₂ I sys bound fuel (r.mapKept f) = (loopB push₁ I sys bound fuel r).mapKept f
  | 0, r => rfl
  | fuel + 1, r => by
    simp only [loopB]
    rw [show (r.mapKept f).outcome = r.outcome from rfl]
    split
    · rw [advanceB_mapKept push₁ push₂ f hf, loopB_mapKept push₁ push₂ f hf I sys bound fuel]
    · rfl

/-- The definition's run keeps one record per step taken. -/
theorem advanceB_kept_len (I : Info) (sys : Core.Behav.Sys) (bound : Nat) (r : RunB (List Step2))
    (h : r.kept.length = r.count) :
    (advanceB (fun ks st => st :: ks) I sys bound r).kept.length = (advanceB (fun ks st => st :: ks) I sys bound r).count := by
  unfold advanceB
  split
  · exact h
  · split
    · exact h
    · exact h
    · simp [h]
    · split <;> simp [h]

theorem loopB_kept_len (I : Info) (sys : Core.Behav.Sys) (bound : Nat) :
    ∀ (fuel : Nat) (r : RunB (List Step2)), r.kept.length = r.count →
      (loopB (fun ks st => st :: ks) I sys bound fuel r).kept.length = (loopB (fun ks st => st :: ks) I sys bound fuel r).count
  | 0, r, h => h
  | fuel + 1, r, h => by
    simp only [loopB]
    split
    · exact loopB_kept_len I sys bound fuel _ (advanceB_kept_len I sys bound r h)
    · exact h

/-- The stream names of the draw slots (format 2's `after:{behavior}:{transition}:{effect}`). -/
def slotNames (I : Info) (sys : Core.Behav.Sys) : List String :=
  sys.samples.map fun s =>
    let b := I.beh s.1
    let tid := ((b.transitions[s.2.1]?).map (·.id)).getD ""
    let kind := match (b.transitions[s.2.1]?).bind (·.effects[s.2.2.1]?) with
      | some (.sample ..) => "sample"
      | some (.send ..) => "size"
      | _ => "after"
    s!"{kind}:{b.id}:{tid}:{s.2.2.1}"

/-- The initial book of a format-2 run. -/
def bookOf (I : Info) (sys : Core.Behav.Sys) : Book :=
  { seed := I.input.scenario.seed, names := slotNames I sys, counts := [],
    sites := ((List.range sys.sig.machines).flatMap fun m =>
      let b := I.beh m
      b.transitions.zipIdx.flatMap fun (t, ti) =>
        (t.effects.zipIdx.filterMap fun (e, ei) => match e with
          | .request .use .. => some ((m, ti, ei), s!"demand:{b.id}:{t.id}:{ei}")
          | _ => none)) ++
      -- the random routes' streams (format 2's `route:{event}:{behavior}`)
      (I.routes.zipIdx.map fun ((_, r), i) => (Core.Behav.routeSite i, s!"route:{r.event}:{r.behavior}")) ++
      -- the links' latency streams (format 2's `latency:{link}`)
      I.input.links.zipIdx.map fun (l, i) => (Core.Behav.linkSite i, s!"latency:{l.id}") }

end Exegra.V2.B
