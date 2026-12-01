import Exegra.ProveB

/-!
What the results of `exegra prove` on the behaviour calculus mean (`ProveB.lean`):
`tcheckB_holds` and `tcheckB_cex` for temporal claims, `verdictOf_holds` for the invariant verdict
a generated proof file states.
-/

namespace Exegra.V2.ProveB

open Exegra
open Exegra.V2.B

/-- **A `holds` of the temporal check covers every reachable product node**, at any depth: no run
of the calculus reaches a node that violates the form (for `eventually`, no complete run ends
without the occurrence or with the expression not true). -/
theorem tcheckB_holds {I : Info} {sys : Core.Behav.Sys} {f : Form} {bound cap n : Nat}
    (h : tcheckB I sys f bound cap = .holds n) :
    ∀ d nd, Gen.Reach (tsysB I sys f) d nd → bad I sys f nd = false := by
  unfold tcheckB at h
  split at h
  · cases h
  · intro d nd hr
    have := Gen.search_sound h d nd hr
    simpa using this

/-- **A counterexample of the temporal check is real**: a path of the product from an initial
node that replays to a violating node. -/
theorem tcheckB_cex {I : Info} {sys : Core.Behav.Sys} {f : Form} {bound cap : Nat} {p : Gen.Path TNode}
    (h : tcheckB I sys f bound cap = .counterexample p) :
    p.root ∈ (tsysB I sys f).init ∧ ∃ t, Gen.greplay (tsysB I sys f) p.root p.picks = some t ∧
      bad I sys f t = true := by
  unfold tcheckB at h
  split at h
  · cases h
  · obtain ⟨hr, -, t, ht, hb⟩ := Gen.search_counterexample_real h
    exact ⟨hr, t, ht, by simpa using hb⟩

/-- **A `holds` verdict of a generated proof file proves the invariant** of the calculus system of
the input text, with no bound. -/
theorem verdictOf_holds {text src : String} {bound cap : Nat} {ns : List Nat}
    (h : verdictOf text src bound cap = ("holds", ns)) :
    ∃ sys I, prepareText text = some (sys, I) ∧
      (Core.Behav.Sys.lts sys).Invariant (fun s => s.ok = true ∧ claimInvB I src s = true) := by
  unfold verdictOf at h
  cases hp : prepareText text with
  | none => simp [hp] at h
  | some v =>
    obtain ⟨sys, I⟩ := v
    refine ⟨sys, I, rfl, ?_⟩
    cases hr : exploreClaim sys I src bound cap with
    | holds k =>
      unfold exploreClaim at hr
      split at hr
      · cases hr
      · exact Core.Behav.explore_holds_invariant hr
    | incomplete why k => cases why <;> simp [hp, hr, Gen.Reason.name] at h
    | counterexample q => simp [hp, hr] at h

end Exegra.V2.ProveB

/-- info: 'Exegra.V2.ProveB.verdictOf_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.V2.ProveB.verdictOf_holds

/-- info: 'Exegra.V2.ProveB.tcheckB_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.V2.ProveB.tcheckB_holds
