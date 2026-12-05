import Exegra.V2.B.Run

/-!
The dispatch of a version-2 input (`V2.runInput`): the calculus path (`traceOfB`) for an input
`Elab.elab` accepts, the legacy interpreter (`traceOf`, marked `"semantics": "legacy"`) for one
outside the fragment; and `Exegra.runAny`, the entry point on JSON text.
-/

namespace Exegra.V2

open Exegra.V2.B

/-- What a run of the calculus scheduler starts from. -/
structure PrepB where
  I : Info
  initial : Conf
  r0 : RunB Unit
  bound : Nat

def prepareB (i : Input) (sys : Core.Behav.Sys) : PrepB :=
  let I := mkInfo i
  let mask := List.replicate sys.faults.length true
  let (pairs, seq) := initPairs I sys mask
  let s0 := initialB sys
  let b0 := bookOf I sys
  let metas := pairs.map (·.2)
  { I, initial := toConf I s0.cfg metas b0, bound := i.scenario.stepLimit,
    r0 := { state := s0, book := b0, metas, seq, kept := (),
            outcome := if s0.cfg.pending.isEmpty then .quiescent else .running } }

/-- The run of the calculus scheduler from `p`, its steps given to `push` from `k0`. -/
def runFromB (sys : Core.Behav.Sys) (p : PrepB) (push : σ → Step2 → σ) (k0 : σ) : RunB σ :=
  loopB push p.I sys p.bound p.bound (p.r0.mapKept fun _ => k0)

theorem runFromB_mapKept {σ τ : Type} (sys : Core.Behav.Sys) (p : PrepB) (push₁ : σ → Step2 → σ)
    (push₂ : τ → Step2 → τ) (f : σ → τ) (hf : ∀ k st, f (push₁ k st) = push₂ (f k) st) (k0 : σ) :
    runFromB sys p push₂ (f k0) = (runFromB sys p push₁ k0).mapKept f := by
  unfold runFromB
  rw [← loopB_mapKept push₁ push₂ f hf]
  rfl

/-- The final configuration of a run of the calculus scheduler, as format 2 encodes it. -/
def finalB (I : Info) (r : RunB σ) : Conf := toConf I r.state.cfg r.metas r.book r.rs r.created r.rcs r.lq

/-- **The trace of an elaborated input**: the fold of `Exec.step` from the format-2 initial state
(every scenario fault active), up to the scenario's step limit, encoded as a format-2 trace. -/
def traceOfB (i : Input) (sys : Core.Behav.Sys) : Trace2 :=
  let p := prepareB i sys
  let r := runFromB sys p (fun ks st => st :: ks) []
  { input := i, initialDraws := [], faults := (envOf i).faultIds, initial := p.initial,
    steps := r.kept.reverse, outcome := r.outcome, final := finalB p.I r }

/-- The run of `traceOfB` stops within the step limit. -/
theorem traceOfB_stops {i : Input} {sys : Core.Behav.Sys} (h1 : 1 ≤ i.scenario.stepLimit) :
    (traceOfB i sys).outcome ≠ .running ∧ (traceOfB i sys).steps.length ≤ i.scenario.stepLimit := by
  unfold traceOfB runFromB
  simp only [List.length_reverse]
  rw [loopB_kept_len _ sys _ _ _ (by simp [RunB.mapKept, prepareB])]
  exact loopB_stops _ _ sys _ _ _ (by simp [RunB.mapKept, prepareB]) (fun _ => by simp [RunB.mapKept, prepareB]; omega)
    (fun _ => by simp [RunB.mapKept, prepareB])

/-- The legacy trace of an input outside the calculus, marked as such. -/
def legacyTrace (t : Value) : Value :=
  match t with
  | .obj k fs => .obj k (fs ++ [("semantics", .str "legacy")])
  | v => v

/-- **Format 2, dispatched**, with the trace written by `write`: an input `Elab.elab` accepts runs on
the calculus scheduler (`traceOfB`); an input outside the fragment runs the legacy interpreter and
its trace says `"semantics": "legacy"`; an ill-typed or non-integer input is refused. -/
def runInputWith (write : Value → String) (i : Input) : Except String String := do
  validate i
  match Elab.«elab» i with
  | .ok sys => pure (write (Encode.trace (traceOfB i sys)))
  | .error (.outOfFragment _) => pure (write (legacyTrace (Encode.trace (traceOf i))))
  | .error r => throw r.message

/-- Run a decoded version-2 input: a refusal, or the trace JSON text. -/
def runInput (i : Input) : Except String String := runInputWith Json.write i

/-- **A run of an elaborated input terminates** (the task's criterion 14, second half; the format-2
counterpart of `runInput_terminates`). For an input the elaborator accepts, whatever `runInput`
returns is the trace of `traceOfB`, the fold of the calculus scheduler, and that run ends with an
outcome other than `running` after at most `stepLimit` steps. -/
theorem runB_terminates {i : Input} {sys : Core.Behav.Sys} {out : String} (h : Elab.«elab» i = .ok sys)
    (hr : runInput i = .ok out) :
    out = Json.write (Encode.trace (traceOfB i sys)) ∧
      (traceOfB i sys).outcome ≠ .running ∧ (traceOfB i sys).steps.length ≤ i.scenario.stepLimit := by
  refine ⟨?_, traceOfB_stops (Elab.elab_stepLimit h)⟩
  unfold runInput runInputWith at hr
  cases hv : validate i with
  | error e => rw [hv] at hr; cases hr
  | ok u =>
    rw [hv, h] at hr
    simp only [bind, Except.bind, pure, Except.pure] at hr
    cases hr; rfl

end Exegra.V2

namespace Exegra

/-- The refusal of a version-1 engine input. -/
def formatOneGone : String :=
  "Version 1 engine inputs are no longer run: format 1 was removed (WG-5681); derive a version-2 input."

/-- The refusal of JSON that is not an engine input. -/
def notAnInput : String := "Not an engine input: \"format\" must be \"exegra-sim-input\" and \"version\" 2."

/-- An engine input, parsed: version 2 runs `V2.runInput`; any other input is refused. -/
def runAnyValue (v : Value) : Except String String :=
  match v with
  | .obj _ root =>
    match objGet? root "version", objGet? root "format" with
    | some (.num x), some (.str "exegra-sim-input") =>
      if x == 2 then do V2.runInput (← V2.Decode.input root) else .error formatOneGone
    | _, _ => .error notAnInput
  | _ => .error notAnInput

/-- `runAnyValue` on JSON text: what `exegra-lean` runs. -/
def runAny (text : String) : Except String String := do
  let v ← Json.parse text
  runAnyValue v

/-- The legacy interpreter on a version-2 input (`V2.traceOf` whatever the elaborator says):
`exegra-lean --legacy`, for the differential check of the calculus path against it. -/
def runAnyLegacy (text : String) : Except String String := do
  let v ← Json.parse text
  match v with
  | .obj _ root =>
    match objGet? root "version", objGet? root "format" with
    | some (.num x), some (.str "exegra-sim-input") =>
      if x == 2 then do V2.runInputLegacy (← V2.Decode.input root) else .error formatOneGone
    | _, _ => .error notAnInput
  | _ => .error notAnInput

end Exegra
/-- info: 'Exegra.V2.runB_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.V2.runB_terminates
