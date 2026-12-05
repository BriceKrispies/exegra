import Exegra.V2.Dispatch
import Exegra.V2.Stream

/-!
# A run whose output is metrics only, without its trace

The definition (`runInputWith`) runs every input keeping every step, and encodes the trace. When the
output is metrics only the trace's steps are not written, so the implementation
(`runInputWithS`, which `Exegra.Impl` runs) folds the measured outputs as the run goes
(`Stream.MAcc`) and keeps no step: what it holds no longer grows with the size of each step's
configuration (claim `metrics-run-memory-independent-of-state-size`). `runInputWithS_eq` proves it
returns exactly what the definition returns, on every input.
-/

namespace Exegra.V2

open Exegra.V2.B Exegra.V2.Stream

/-- Mapping the definition's kept steps (newest first) to their fold turns keeping into folding. -/
def foldKept (i : Input) (initial : Conf) (ks : List Step2) : MAcc := ks.reverse.foldl (MAcc.push i) (MAcc.init i initial)

theorem foldKept_cons (i : Input) (initial : Conf) (ks : List Step2) (st : Step2) :
    foldKept i initial (st :: ks) = MAcc.push i (foldKept i initial ks) st := by
  simp [foldKept, List.foldl_append]

/-- The trace of a run outside the calculus, its measured outputs folded as it goes. -/
def traceS (i : Input) : Value :=
  let p := runPrep i
  let r := runFrom p (MAcc.push i) (MAcc.init i p.initial)
  Encode.traceParts i p.initialDraws p.env.faultIds [] r.kept.n r.outcome r.config.conf
    (fun _ => metricsOf i r.kept)

/-- The trace of a run of the calculus scheduler, its measured outputs folded as it goes. -/
def traceSB (i : Input) (sys : Core.Behav.Sys) : Value :=
  let p := prepareB i sys
  let r := runFromB sys p (MAcc.push i) (MAcc.init i p.initial)
  Encode.traceParts i [] (envOf i).faultIds [] r.kept.n r.outcome (finalB p.I r) (fun _ => metricsOf i r.kept)

theorem init_n (i : Input) (c : Conf) : (MAcc.init i c).n = 0 := rfl

theorem traceS_eq (i : Input) (h : (i.scenario.output == "metrics") = true) :
    traceS i = Encode.trace (traceOf i) := by
  unfold traceS Encode.trace traceOf
  simp only [h, ↓reduceIte]
  rw [show MAcc.init i (runPrep i).initial = foldKept i (runPrep i).initial [] from rfl,
      runFrom_mapKept (runPrep i) (fun ks st => st :: ks) (MAcc.push i) (foldKept i (runPrep i).initial)
        (fun ks st => foldKept_cons i _ ks st)]
  generalize runFrom (runPrep i) (fun ks st => st :: ks) [] = r
  have hm := metrics_fold
    (Trace2.mk i (runPrep i).initialDraws (runPrep i).env.faultIds (runPrep i).initial r.kept.reverse r.outcome r.config.conf)
  simp only at hm
  simp only [RunS.mapKept, foldKept, push_n, init_n, Nat.zero_add, List.length_reverse, hm]

theorem traceSB_eq (i : Input) (sys : Core.Behav.Sys) (h : (i.scenario.output == "metrics") = true) :
    traceSB i sys = Encode.trace (traceOfB i sys) := by
  unfold traceSB Encode.trace traceOfB
  simp only [h, ↓reduceIte]
  rw [show MAcc.init i (prepareB i sys).initial = foldKept i (prepareB i sys).initial [] from rfl,
      runFromB_mapKept sys (prepareB i sys) (fun ks st => st :: ks) (MAcc.push i) (foldKept i (prepareB i sys).initial)
        (fun ks st => foldKept_cons i _ ks st)]
  generalize runFromB sys (prepareB i sys) (fun ks st => st :: ks) [] = r
  have hm := metrics_fold
    (Trace2.mk i [] (envOf i).faultIds (prepareB i sys).initial r.kept.reverse r.outcome (finalB (prepareB i sys).I r))
  simp only at hm
  have hf : finalB (prepareB i sys).I (r.mapKept (foldKept i (prepareB i sys).initial)) = finalB (prepareB i sys).I r := rfl
  rw [hf]
  simp only [RunB.mapKept, foldKept, push_n, init_n, Nat.zero_add, List.length_reverse, hm]

/-- **Format 2, dispatched, folding the measured outputs of a run whose output is metrics only**:
what `Exegra.Impl` runs. Every other input runs the definition (`runInputWith`). -/
def runInputWithS (write : Value → String) (i : Input) : Except String String :=
  if i.scenario.output == "metrics" then do
    validate i
    match Elab.«elab» i with
    | .ok sys => pure (write (traceSB i sys))
    | .error (.outOfFragment _) => pure (write (legacyTrace (traceS i)))
    | .error r => throw r.message
  else runInputWith write i

/-- **Folding returns what the definition returns**, on every input. -/
theorem runInputWithS_eq (write : Value → String) (i : Input) : runInputWithS write i = runInputWith write i := by
  unfold runInputWithS
  split
  · rename_i h
    unfold runInputWith
    simp only [traceSB_eq i _ h, traceS_eq i h]
    rfl
  · rfl

end Exegra.V2

/-- info: 'Exegra.V2.runInputWithS_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.V2.runInputWithS_eq

/-- info: 'Exegra.V2.Stream.metrics_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.V2.Stream.metrics_fold
