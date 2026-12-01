import Exegra.Elab
import Exegra.Core.BehavExecSound

/-!
The run of the proved scheduler on an elaborated input reaches only reachable states (`runB_reach`),
apart from `Elab.lean` so that the elaborator does not import the proofs of the calculus.
-/

namespace Exegra.V2

/-- **Every state of a run of the proved scheduler is reachable** (the task's criterion 14, first
half): for an input the elaborator accepts, every configuration of the run of `Exec.step` from the
format-2 initial state, up to the scenario's step limit and with any stream positions, is a
reachable state of the calculus. -/
theorem runB_reach {i : Input} {sys : Core.Behav.Sys} (h : Elab.«elab» i = .ok sys) :
    ∀ b : Core.Behav.Book, ∀ s ∈ (Core.Behav.Exec.run sys i.scenario.stepLimit (initialB sys) b).states,
      (Core.Behav.Sys.lts sys).Reach s := by
  intro b
  exact Core.Behav.run_reach (Elab.elab_wf h) _ b
    (.init ⟨List.replicate sys.faults.length true, List.length_replicate, rfl⟩)

end Exegra.V2

/-- info: 'Exegra.V2.runB_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.V2.runB_reach
