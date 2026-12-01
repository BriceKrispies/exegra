import Exegra.ProveLive
import Exegra.ProveBSound

/-!
What the results of `exegra prove`'s model checking part mean (`ProveLive.lean`):
`invariant_of_certificate` for a closed-set certificate, `liveVerdictOf_proved` and
`liveVerdictOf_violated_GF` / `_FG` for the liveness verdict a generated proof file states.
-/

namespace Exegra.V2.ProveLive

open Exegra
open Exegra.V2.B
open Exegra.V2.ProveB
open Exegra.Core.LTS

/-- **The invariant a closed-set certificate proves**, in the form `s.ok = true ∧ P s`. -/
theorem invariant_of_certificate {text src : String} {L : List State}
    (h : checkClosed (Core.Behav.Exec.enum (sysOfText text)) L (invP text src) = true) :
    (Core.Behav.Sys.lts (sysOfText text)).Invariant (fun s => s.ok = true ∧ invP text src s = true) := by
  intro s hs
  have := checkClosed_sound _ L _ h s hs
  refine ⟨?_, this⟩
  unfold invP at this
  cases hp : prepareText text with
  | none => rw [hp] at this; cases this
  | some v =>
    obtain ⟨_, I⟩ := v
    rw [hp] at this
    simp only [Bool.and_eq_true] at this
    exact this.1

theorem liveVerdictOf_eq {text form src : String} {fair : List String} {bound cap : Nat} {v : LVerdict}
    (h : liveVerdictOf text form src fair bound cap = v) (hv : v ≠ .refused) :
    ∃ sys I fm, prepareText text = some (sys, I) ∧ formOf form = some fm ∧
      liveVerdict sys I fm src fair bound cap = v := by
  unfold liveVerdictOf at h
  split at h
  · rename_i sys I fm hp hf
    exact ⟨sys, I, fm, hp, hf, h⟩
  · exact absurd h.symm hv

/-- **A `proved` verdict of `GF p`**: every weakly fair run of the calculus system of the text is in
`p` infinitely often. -/
theorem liveVerdictOf_proved {text src : String} {fair : List String} {bound cap : Nat}
    (h : liveVerdictOf text "GF" src fair bound cap = .proved) :
    ∀ r : Core.LTS.Run (Core.Behav.Sys.lts (sysOfText text)),
      r.WeakFair (Core.Behav.fairOf (liveFair text fair)) → (□◇ (fun s => liveP text src s = true)) r := by
  obtain ⟨sys, I, fm, hp, hf, hv⟩ := liveVerdictOf_eq h (by decide)
  simp only [formOf, Option.some.injEq] at hf
  subst hf
  have e1 : sysOfText text = sys := by simp [sysOfText, hp]
  have e2 : liveFair text fair = fairLabels I fair := by simp [liveFair, hp]
  have e3 : liveP text src = fun s => s.ok && claimInvB I src s := by funext s; simp [liveP, invP, hp]
  rw [e1, e2, e3]
  unfold liveVerdict at hv
  dsimp only at hv
  split at hv
  · cases hv
  · split at hv
    · rename_i hr
      exact Core.Behav.rankProves_sound hr.2
    · split at hv <;> cases hv

/-- **A `violated` verdict of `GF p`**: not every weakly fair run is in `p` infinitely often. -/
theorem liveVerdictOf_violated_GF {text src : String} {fair : List String} {bound cap : Nat}
    (h : liveVerdictOf text "GF" src fair bound cap = .violated) :
    ¬ ∀ r : Core.LTS.Run (Core.Behav.Sys.lts (sysOfText text)),
      r.WeakFair (Core.Behav.fairOf (liveFair text fair)) → (□◇ (fun s => liveP text src s = true)) r := by
  obtain ⟨sys, I, fm, hp, hf, hv⟩ := liveVerdictOf_eq h (by decide)
  simp only [formOf, Option.some.injEq] at hf
  subst hf
  have e1 : sysOfText text = sys := by simp [sysOfText, hp]
  have e2 : liveFair text fair = fairLabels I fair := by simp [liveFair, hp]
  have e3 : liveP text src = fun s => s.ok && claimInvB I src s := by funext s; simp [liveP, invP, hp]
  rw [e1, e2, e3]
  unfold liveVerdict at hv
  dsimp only at hv
  split at hv
  · cases hv
  · split at hv
    · cases hv
    · split at hv
      · rename_i hl
        apply Core.Behav.lassoSearch_refutes_GF (bound := bound) (cap := cap)
        rw [hl]; rfl
      · cases hv
      · cases hv

/-- **A `violated` verdict of `FG p`**: not every weakly fair run is eventually always in `p`. -/
theorem liveVerdictOf_violated_FG {text src : String} {fair : List String} {bound cap : Nat}
    (h : liveVerdictOf text "FG" src fair bound cap = .violated) :
    ¬ ∀ r : Core.LTS.Run (Core.Behav.Sys.lts (sysOfText text)),
      r.WeakFair (Core.Behav.fairOf (liveFair text fair)) → (◇□ (fun s => liveP text src s = true)) r := by
  obtain ⟨sys, I, fm, hp, hf, hv⟩ := liveVerdictOf_eq h (by decide)
  simp only [formOf, Option.some.injEq] at hf
  subst hf
  have e1 : sysOfText text = sys := by simp [sysOfText, hp]
  have e2 : liveFair text fair = fairLabels I fair := by simp [liveFair, hp]
  have e3 : liveP text src = fun s => s.ok && claimInvB I src s := by funext s; simp [liveP, invP, hp]
  rw [e1, e2, e3]
  unfold liveVerdict at hv
  dsimp only at hv
  split at hv
  · cases hv
  · split at hv
    · rename_i hc; exact absurd hc.1 (by decide)
    · split at hv
      · rename_i hl
        apply Core.Behav.lassoSearch_refutes_FG (bound := bound) (cap := cap)
        rw [hl]; rfl
      · cases hv
      · cases hv

end Exegra.V2.ProveLive

/-- info: 'Exegra.V2.ProveLive.invariant_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.V2.ProveLive.invariant_of_certificate

/-- info: 'Exegra.V2.ProveLive.liveVerdictOf_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.V2.ProveLive.liveVerdictOf_proved

/-- info: 'Exegra.V2.ProveLive.liveVerdictOf_violated_GF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.V2.ProveLive.liveVerdictOf_violated_GF

/-- info: 'Exegra.V2.ProveLive.liveVerdictOf_violated_FG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.V2.ProveLive.liveVerdictOf_violated_FG
