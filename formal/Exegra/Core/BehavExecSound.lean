import Exegra.Core.BehavExec
import Exegra.Core.Behav

/-!
The soundness of the executable scheduler of `Core/BehavExec.lean` (M2.3): `step_sound`,
`step_failed`: every committed step is a step of `Sys.lts` with the label the record names, and a
failed step is a step to the explicit error state; `idle_deadlocked`, `stopped_deadlocked`: when the
scheduler stops on a sorted queue the relation has no step either; `step_live`;
`run_quiescent_deadlocked`, `run_reach`: every state of a run is reachable. They rest on the proof
modules of the calculus (`Cfg.Sorted`, `sorted_invariant`), which the executable modules do not import.
-/

namespace Exegra.Core.Behav

open Exegra.Core.LTS

theorem Exec.step_sound {sys : Sys} {s s' : State} {b b' : Book} {r : Rec} (_hwf : sys.WF)
    (_hs : s.cfg.Sorted) (h : Exec.step sys s b = .committed r s' b') :
    (Sys.lts sys).step s (Exec.label r) s' := by
  cases s with
  | err m c => simp [Exec.step] at h
  | run m c =>
    simp only [Exec.step] at h
    split at h
    · cases h
    · split at h
      · split at h
        · rename_i c' hd
          cases h
          exact deliver_eq_step.mp (by simp only [Exec.label]; rw [hd]; rfl)
        · cases h
        · cases h
      · cases h

theorem Exec.step_failed {sys : Sys} {s : State} {b : Book} {r : Rec} (_hwf : sys.WF)
    (_hs : s.cfg.Sorted) (h : Exec.step sys s b = .failed r) :
    (Sys.lts sys).step s (Exec.label r) (.err s.mask s.cfg) := by
  cases s with
  | err m c => simp [Exec.step] at h
  | run m c =>
    simp only [Exec.step] at h
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · rename_i err hd
          cases h
          exact deliver_eq_step.mp (by simp only [Exec.label]; rw [hd]; rfl)
        · cases h
      · cases h

/-- On a sorted queue whose head is not after `stopAt`, the head can be delivered with world draws
that fit its draw program (the route draws, then the draws of the settling). -/
theorem deliverAt_head_some {sys : Sys} {mask : List Bool} {c : Cfg} {e : Entry} {rest : List Entry}
    {wds : List Nat} (hp : c.pending = e :: rest) (hs : c.Sorted)
    (hstop : sys.stopAt.all (fun s => decide (e.time ≤ s)) = true)
    (hr : DrawsFit (wds.take (sys.nR c e)) (routeHoles sys c e))
    (hw : DrawsFit (wds.drop (sys.nR c e)) (holesAt sys mask c e (wds.take (sys.nR c e)))) :
    deliverAt sys mask c 0 wds ≠ none := by
  have hmin : c.pending.all (fun x => decide (e.time ≤ x.time)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro x hx
    have hs' : c.pending.Pairwise (fun a b => a.time ≤ b.time) := hs
    rw [hp] at hx hs'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp hs').1 x hx
  have hk : c.pending.idxOf? e = some 0 := by rw [hp]; simp [List.idxOf?_cons]
  have nil_of : ∀ {ws : List Nat}, DrawsFit ws [] → ws = [] := fun h => List.length_eq_zero_iff.mp h.1
  rw [deliverAt_eq]; unfold deliverWith
  rw [hp]
  simp only [List.getElem?_cons_zero]
  rw [← hp, hmin, hstop]
  simp only [Bool.and_self, ite_true]
  unfold holesAt at hw
  split
  · rename_i hkind
    rw [hkind] at hw
    simp only [] at hw
    rcases routeOf_fit.2 hr with ⟨c1, e1, hro⟩ | ⟨err, hro⟩
    · rw [hro] at hw ⊢
      simp only [] at hw
      simp only [if_true]
      obtain ⟨hfr, he1⟩ := routeOf_frame hro
      have hpop := Frame.pop_eq_popE hfr he1 hk
      have hpopP := popP_eq_popEP hpop
      unfold deliverEvent
      simp only [hpopP, hpop]
      by_cases hdr : ((sys.active mask).any fun p => p.snd.hits [FKind.drop, FKind.lose] e1.event
          (c1.attemptsOf e1.event + 1) e1.time) = true
      · simp only [hdr, ↓reduceIte] at hw ⊢; rw [if_pos (nil_of hw)]; simp
      · simp only [hdr, Bool.false_eq_true, ↓reduceIte] at hw ⊢
        cases hf : List.find? (fun p => p.snd.hits [FKind.delay, FKind.retry] e1.event (c1.attemptsOf e1.event + 1)
            e1.time && !e1.done.contains p.fst) (sys.active mask) with
        | some p =>
          rw [hf] at hw; simp only [] at hw ⊢
          rw [if_pos (nil_of hw)]; simp
        | none =>
          rw [hf] at hw; simp only [] at hw ⊢
          cases hwin : winners sys (sys.active mask) (c1.popEP (sys.active mask) sys.sig.machines e e1) e1 with
          | error err => rw [hwin] at hw; simp only [] at hw ⊢; rw [if_pos (nil_of hw)]; simp
          | ok ws =>
            rw [hwin] at hw; simp only [phase2Fast_eq] at hw ⊢
            cases hph : phase2 sys (c1.popEP (sys.active mask) sys.sig.machines e e1) e1 ws c1.machines with
            | error err => rw [hph] at hw; simp only [] at hw ⊢; rw [if_pos (nil_of hw)]; simp
            | ok r =>
              obtain ⟨ms, bs⟩ := r
              rw [hph] at hw; simp only [] at hw ⊢
              unfold settleFill
              rw [if_pos hw]; simp
    · rw [hro] at hw ⊢
      simp only [] at hw
      simp only [nil_of hw, and_self, if_true]; simp
  · rename_i hkind
    split at hw
    · rename_i h'; exact absurd h' hkind
    · unfold worldFill
      rw [nR_world hkind, List.drop_zero] at hw
      rw [if_pos hw]; simp

/-- The head of a sorted queue is delivered with any draws in the supports and world draws that fit
the step's draw program, unless `stopAt` forbids it. -/
theorem deliver_head_some {sys : Sys} {mask : List Bool} {c : Cfg} {e : Entry} {rest : List Entry}
    (ds : List Nat) (hd : DrawsOk sys ds) (wds : List Nat)
    (hr : DrawsFit (wds.take (sys.nR c e)) (routeHoles sys c e))
    (hw : DrawsFit (wds.drop (sys.nR c e)) (Exec.holes sys mask c e ds (wds.take (sys.nR c e))))
    (hp : c.pending = e :: rest) (hs : c.Sorted) (hstop : sys.stopAt.all (fun s => decide (e.time ≤ s)) = true) :
    deliver sys mask c ⟨e, ds, wds⟩ ≠ none := by
  unfold deliver
  simp only [hd, if_true]
  rw [hp]
  simp only [List.idxOf?_cons, BEq.rfl, if_true]
  exact deliverAt_head_some (sys := sys.resolve ds) hp hs hstop hr hw

theorem drawsW_length (hs : List ((Nat × Nat × Nat) × Dist)) (b : Book) : (Exec.drawsW hs b).1.length = hs.length :=
  (Exec.drawsW_fit hs b).1

theorem Exec.labelOf_ok {sys : Sys} (hwf : sys.WF) (mask : List Bool) (c : Cfg) (e : Entry) (b : Book) :
    DrawsOk sys (Exec.labelOf sys mask c e b).1.draws ∧
      DrawsFit ((Exec.labelOf sys mask c e b).1.wdraws.take (sys.nR c e)) (routeHoles sys c e) ∧
      DrawsFit ((Exec.labelOf sys mask c e b).1.wdraws.drop (sys.nR c e))
        (Exec.holes sys mask c e (Exec.labelOf sys mask c e b).1.draws
          ((Exec.labelOf sys mask c e b).1.wdraws.take (sys.nR c e))) := by
  have hl : (Exec.drawsW (routeHoles sys c e) b).1.length = sys.nR c e := drawsW_length _ _
  simp only [Exec.labelOf]
  rw [← hl, List.take_left, List.drop_left]
  exact ⟨Exec.drawsOf_ok hwf mask c e _ _, Exec.drawsW_fit _ _, Exec.drawsW_fit _ _⟩

theorem Exec.labelOf_entry (sys : Sys) (mask : List Bool) (c : Cfg) (e : Entry) (b : Book) :
    (Exec.labelOf sys mask c e b).1 = ⟨e, (Exec.labelOf sys mask c e b).1.draws,
      (Exec.labelOf sys mask c e b).1.wdraws⟩ := rfl

theorem Exec.idle_deadlocked {sys : Sys} {s : State} {b : Book} (hwf : sys.WF) (hs : s.cfg.Sorted)
    (h : Exec.step sys s b = .idle) : (Sys.lts sys).Deadlocked s := by
  cases s with
  | err m c => exact err_deadlocked sys m c
  | run m c =>
    simp only [Exec.step] at h
    split at h
    · rename_i hp; exact deadlocked_of_pending_nil sys m c hp
    · rename_i e rest hp
      split at h
      · split at h
        · cases h
        · cases h
        · rename_i hnone
          obtain ⟨h1, h2⟩ := Exec.labelOf_ok hwf m c e b
          rw [Exec.labelOf_entry] at hnone
          exact absurd hnone (deliver_head_some _ h1 _ h2.1 h2.2 hp hs ‹_›)
      · cases h

theorem Exec.stopped_deadlocked {sys : Sys} {s : State} {b : Book} (hs : s.cfg.Sorted)
    (h : Exec.step sys s b = .stopped) : (Sys.lts sys).Deadlocked s := by
  cases s with
  | err m c => exact err_deadlocked sys m c
  | run m c =>
    simp only [Exec.step] at h
    split at h
    · cases h
    · rename_i e rest hp
      split at h
      · split at h <;> cases h
      · rename_i hstop
        intro l t hst
        obtain ⟨_, hc1, hc2, hc3⟩ := Step.ready (show Step sys m c l t from hst)
        apply hstop
        simp only [Option.all_eq_true, decide_eq_true_eq]
        intro s hsome
        have hs' : c.pending.Pairwise (fun a b => a.time ≤ b.time) := hs
        rw [hp] at hs' hc1
        have hex : e.time ≤ l.entry.time := by
          rcases List.mem_cons.mp hc1 with h | h
          · rw [h]; exact Nat.le_refl _
          · exact (List.pairwise_cons.mp hs').1 _ h
        exact Nat.le_trans hex (hc3 s hsome)

/-- **The scheduler makes progress**: on a sorted queue it is idle only when nothing is pending. -/
theorem Exec.step_live {sys : Sys} {m : List Bool} {c : Cfg} {b : Book} (hwf : sys.WF) (hs : c.Sorted)
    (h : Exec.step sys (.run m c) b = .idle) : c.pending = [] := by
  simp only [Exec.step] at h
  split at h
  · assumption
  · rename_i e rest hp
    split at h
    · split at h
      · cases h
      · cases h
      · rename_i hnone
        obtain ⟨h1, h2⟩ := Exec.labelOf_ok hwf m c e b
        rw [Exec.labelOf_entry] at hnone
        exact absurd hnone (deliver_head_some _ h1 _ h2.1 h2.2 hp hs ‹_›)
    · cases h

/-- **A quiescent run ends in a deadlocked state**: the relation has no step from its last state. -/
theorem run_quiescent_deadlocked {sys : Sys} (hwf : sys.WF) : (fuel : Nat) → {s : State} → (b : Book) →
    (Sys.lts sys).Reach s → (Exec.run sys fuel s b).ending = .quiescent →
      ∀ t, (Exec.run sys fuel s b).states.getLast? = some t → (Sys.lts sys).Deadlocked t
  | 0, s, b, hr, he, t, ht => by
    simp only [Exec.run, List.getLast?_singleton, Option.some.injEq] at ht he
    subst ht
    have hs := sorted_invariant sys hwf s hr
    simp only [Exec.endAt] at he
    cases h : Exec.step sys s b with
    | idle => exact Exec.idle_deadlocked hwf hs h
    | stopped => exact Exec.stopped_deadlocked hs h
    | committed => simp [h] at he
    | failed => simp [h] at he
  | fuel + 1, s, b, hr, he, t, ht => by
    have hs := sorted_invariant sys hwf s hr
    cases h : Exec.step sys s b with
    | idle =>
      simp only [Exec.run, h, List.getLast?_singleton, Option.some.injEq] at ht
      subst ht; exact Exec.idle_deadlocked hwf hs h
    | stopped =>
      simp only [Exec.run, h, List.getLast?_singleton, Option.some.injEq] at ht
      subst ht; exact Exec.stopped_deadlocked hs h
    | failed r =>
      simp only [Exec.run, h, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at ht
      subst ht
      exact err_deadlocked sys _ _
    | committed r s' b' =>
      simp only [Exec.run, h] at he ht
      have hr' : (Sys.lts sys).Reach s' := .step hr (Exec.step_sound hwf hs h)
      have hne : (Exec.run sys fuel s' b').states ≠ [] := by
        cases fuel with
        | zero => simp [Exec.run]
        | succ f => simp only [Exec.run]; split <;> simp
      rw [List.getLast?_cons_of_ne_nil hne] at ht
      exact run_quiescent_deadlocked hwf fuel b' hr' he t ht

/-- **Every state of a run is reachable** from a reachable start. -/
theorem run_reach {sys : Sys} (hwf : sys.WF) : (fuel : Nat) → {s : State} → (b : Book) →
    (Sys.lts sys).Reach s → ∀ t ∈ (Exec.run sys fuel s b).states, (Sys.lts sys).Reach t
  | 0, s, b, hr, t, ht => by simp [Exec.run] at ht; subst ht; exact hr
  | fuel + 1, s, b, hr, t, ht => by
    have hsorted : s.cfg.Sorted := sorted_invariant sys hwf s hr
    simp only [Exec.run] at ht
    split at ht
    · rename_i r s' b' h
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hr
      · exact run_reach hwf fuel b' (.step hr (Exec.step_sound hwf hsorted h)) t ht
    · rename_i r h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hr
      · exact .step hr (Exec.step_failed hwf hsorted h)
    · simp at ht; subst ht; exact hr

end Exegra.Core.Behav

/-- info: 'Exegra.Core.Behav.run_quiescent_deadlocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.Core.Behav.run_quiescent_deadlocked
