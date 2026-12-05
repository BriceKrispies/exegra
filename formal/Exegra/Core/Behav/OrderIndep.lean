import Exegra.Core.Behav.Facts

/-! The delivery does not depend on the order of the winners; a targeted entry reaches only its target. -/

namespace Exegra.Core.Behav

/-! ### Phase 2 does not depend on the order of the winners -/

/-- The machines after phase 2, if it succeeds. -/
def machinesAfter (r : Except Err (List MState × Emitted)) : Option (List MState) :=
  r.toOption.map Prod.fst

theorem machinesAfter_cons_ok {sys : Sys} {c : Cfg} {e : Entry} {w : Winner sys}
    {ws : List (Winner sys)} {ms : List MState} {own st : MState} {out : Out}
    (hown : ms[w.mach.val]? = some own) (hf : fireOne sys c e w own = .ok (st, out)) :
    machinesAfter (phase2 sys c e (w :: ws) ms) =
      machinesAfter (phase2 sys c e ws (ms.set w.mach.val st)) := by
  simp only [phase2, hown, hf]
  cases phase2 sys c e ws (ms.set w.mach.val st) with
  | error err => rfl
  | ok r => rfl

/-- Two winners on distinct machines can be swapped. -/
theorem phase2_swap {sys : Sys} {c : Cfg} {e : Entry} (w₁ w₂ : Winner sys)
    (ws : List (Winner sys)) (ms : List MState) (hne : w₁.mach.val ≠ w₂.mach.val) :
    machinesAfter (phase2 sys c e (w₁ :: w₂ :: ws) ms) =
      machinesAfter (phase2 sys c e (w₂ :: w₁ :: ws) ms) := by
  have hne' : w₂.mach.val ≠ w₁.mach.val := fun h => hne h.symm
  have g₁ : ∀ s, (ms.set w₂.mach.val s)[w₁.mach.val]? = ms[w₁.mach.val]? :=
    fun _ => List.getElem?_set_ne hne'
  have g₂ : ∀ s, (ms.set w₁.mach.val s)[w₂.mach.val]? = ms[w₂.mach.val]? :=
    fun _ => List.getElem?_set_ne hne
  cases h₁ : ms[w₁.mach.val]? with
  | none =>
    cases h₂ : ms[w₂.mach.val]? with
    | none => simp [machinesAfter, Except.toOption, phase2, h₁, h₂]
    | some o₂ =>
      cases f₂ : fireOne sys c e w₂ o₂ with
      | error err => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₂]
      | ok r₂ => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₂, g₁]
  | some o₁ =>
    cases f₁ : fireOne sys c e w₁ o₁ with
    | error err =>
      cases h₂ : ms[w₂.mach.val]? with
      | none => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₁]
      | some o₂ =>
        cases f₂ : fireOne sys c e w₂ o₂ with
        | error err₂ => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₁, f₂]
        | ok r₂ => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₁, f₂, g₁]
    | ok r₁ =>
      obtain ⟨s₁, out₁⟩ := r₁
      cases h₂ : ms[w₂.mach.val]? with
      | none => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₁, g₂]
      | some o₂ =>
        cases f₂ : fireOne sys c e w₂ o₂ with
        | error err => simp [machinesAfter, Except.toOption, phase2, h₁, h₂, f₁, f₂, g₂]
        | ok r₂ =>
          obtain ⟨s₂, out₂⟩ := r₂
          have h₂' : (ms.set w₁.mach.val s₁)[w₂.mach.val]? = some o₂ := by rw [g₂, h₂]
          have h₁' : (ms.set w₂.mach.val s₂)[w₁.mach.val]? = some o₁ := by rw [g₁, h₁]
          rw [machinesAfter_cons_ok h₁ f₁, machinesAfter_cons_ok h₂' f₂,
            machinesAfter_cons_ok h₂ f₂, machinesAfter_cons_ok h₁' f₁,
            List.set_comm s₁ s₂ hne]

/-- The machines of two winner lists are distinct when the second is a permutation of the first. -/
theorem nodup_map_of_perm {sys : Sys} {ws ws' : List (Winner sys)} (hp : ws.Perm ws')
    (hnd : (ws.map (·.mach)).Nodup) : (ws'.map (·.mach)).Nodup :=
  (hp.map (·.mach)).nodup hnd

/-- **Phase 2 is independent of the order of the winners, for every starting list.** -/
theorem phase2_perm_from {sys : Sys} {c : Cfg} {e : Entry} {ws ws' : List (Winner sys)}
    (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup) (ms : List MState) :
    machinesAfter (phase2 sys c e ws ms) = machinesAfter (phase2 sys c e ws' ms) := by
  induction hp generalizing ms with
  | nil => rfl
  | cons w _ ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    cases h : ms[w.mach.val]? with
    | none => simp only [machinesAfter, phase2, h]
    | some own =>
      cases f : fireOne sys c e w own with
      | error err => simp only [machinesAfter, phase2, h, f]
      | ok r =>
        obtain ⟨st, out⟩ := r
        rw [machinesAfter_cons_ok h f, machinesAfter_cons_ok h f]
        exact ih hnd' _
  | swap x y l =>
    have hne : y.mach ≠ x.mach := by
      have := (List.nodup_cons.mp hnd).1
      intro heq
      apply this
      simp only [List.map_cons, heq]
      exact List.mem_cons_self
    exact phase2_swap y x l ms (fun h => hne (Fin.ext h))
  | trans h₁₂ _ ih₁ ih₂ =>
    exact (ih₁ hnd ms).trans (ih₂ (nodup_map_of_perm h₁₂ hnd) ms)

/-- **Snapshot phase 2 is order-independent** (plan-M2, M2.1 and M2.7). When the winners are on
distinct machines (a machine is one instance: the instances of a counted behaviour are distinct
machines), the machines after phase 2 are the same for every order of the winners (or phase 2 fails
in both orders; which error is reported may depend on the order). Every expression reads other
machines, their control states and the aggregates `count`, `sum`, `min`, `max` over instances from
the start-of-step snapshot `c` (`Ref.eval`, `ctxOf`), so this holds with aggregates and replies.
The emitted blocks are `phase2_perm_emitted`; the whole delivery is `deliver_perm`. -/
theorem phase2_perm {sys : Sys} {c : Cfg} {e : Entry}
    {ws ws' : List (Winner sys)} (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup) :
    (phase2 sys c e ws c.machines).toOption.map Prod.fst =
      (phase2 sys c e ws' c.machines).toOption.map Prod.fst :=
  phase2_perm_from hp hnd c.machines

/-! ### The emitted blocks are permutations -/

/-- `phase2` succeeds exactly when `machinesAfter` is defined. -/
theorem phase2_ok_iff {sys : Sys} {c : Cfg} {e : Entry} {ws : List (Winner sys)}
    {ms : List MState} : (∃ r, phase2 sys c e ws ms = .ok r) ↔ (machinesAfter (phase2 sys c e ws ms)).isSome := by
  cases phase2 sys c e ws ms with
  | error err => simp [machinesAfter, Except.toOption]
  | ok r => simp [machinesAfter, Except.toOption]

theorem phase2_swap_emitted {sys : Sys} {c : Cfg} {e : Entry} (w₁ w₂ : Winner sys)
    (ws : List (Winner sys)) (ms : List MState) (hne : w₁.mach.val ≠ w₂.mach.val)
    {r r' : List MState × Emitted}
    (h : phase2 sys c e (w₁ :: w₂ :: ws) ms = .ok r)
    (h' : phase2 sys c e (w₂ :: w₁ :: ws) ms = .ok r') : r.2.Perm r'.2 := by
  have hne' : w₂.mach.val ≠ w₁.mach.val := fun h => hne h.symm
  -- In both orders the first two fires and the recursive call must succeed.
  cases h₁ : ms[w₁.mach.val]? with
  | none => simp only [phase2, h₁] at h; simp at h
  | some o₁ =>
  cases f₁ : fireOne sys c e w₁ o₁ with
  | error err => simp only [phase2, h₁, f₁] at h; simp at h
  | ok p₁ =>
  obtain ⟨s₁, out₁⟩ := p₁
  cases h₂ : ms[w₂.mach.val]? with
  | none => simp only [phase2, h₂] at h'; simp at h'
  | some o₂ =>
  cases f₂ : fireOne sys c e w₂ o₂ with
  | error err => simp only [phase2, h₂, f₂] at h'; simp at h'
  | ok p₂ =>
  obtain ⟨s₂, out₂⟩ := p₂
  have h₂' : (ms.set w₁.mach.val s₁)[w₂.mach.val]? = some o₂ := by
    rw [List.getElem?_set_ne hne, h₂]
  have h₁' : (ms.set w₂.mach.val s₂)[w₁.mach.val]? = some o₁ := by
    rw [List.getElem?_set_ne hne', h₁]
  have hc : (ms.set w₂.mach.val s₂).set w₁.mach.val s₁ =
      (ms.set w₁.mach.val s₁).set w₂.mach.val s₂ := (List.set_comm s₁ s₂ hne).symm
  simp only [phase2, h₁, f₁, h₂', f₂] at h
  simp only [phase2, h₂, f₂, h₁', f₁, hc] at h'
  cases hr : phase2 sys c e ws ((ms.set w₁.mach.val s₁).set w₂.mach.val s₂) with
  | error err => rw [hr] at h; simp at h
  | ok q =>
    obtain ⟨ms', outs⟩ := q
    rw [hr] at h h'
    have e1 := Except.ok.inj h
    have e2 := Except.ok.inj h'
    subst e1; subst e2
    exact List.Perm.swap _ _ _

/-- The emitted blocks in two orders are permutations, when both succeed. -/
theorem phase2_perm_emitted_from {sys : Sys} {c : Cfg} {e : Entry} {ws ws' : List (Winner sys)}
    (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup) (ms : List MState)
    {r r' : List MState × Emitted}
    (h : phase2 sys c e ws ms = .ok r) (h' : phase2 sys c e ws' ms = .ok r') : r.2.Perm r'.2 := by
  induction hp generalizing ms r r' with
  | nil =>
    simp only [phase2] at h h'
    rw [← Except.ok.inj h, ← Except.ok.inj h']
  | cons w _ ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    cases ho : ms[w.mach.val]? with
    | none => simp only [phase2, ho] at h; simp at h
    | some own =>
      cases f : fireOne sys c e w own with
      | error err => simp only [phase2, ho, f] at h; simp at h
      | ok p =>
        obtain ⟨st, out⟩ := p
        simp only [phase2, ho, f] at h h'
        cases hr : phase2 sys c e _ (ms.set w.mach.val st) with
        | error err => rw [hr] at h; simp at h
        | ok q =>
          cases hr' : phase2 sys c e _ (ms.set w.mach.val st) with
          | error err => rw [hr'] at h'; simp at h'
          | ok q' =>
            rw [hr] at h
            rw [hr'] at h'
            rw [← Except.ok.inj h, ← Except.ok.inj h']
            exact (ih hnd' _ hr hr').cons _
  | swap x y l =>
    have hne : y.mach ≠ x.mach := by
      have := (List.nodup_cons.mp hnd).1
      intro heq
      apply this
      simp only [List.map_cons, heq]
      exact List.mem_cons_self
    exact phase2_swap_emitted y x l ms (fun h => hne (Fin.ext h)) h h'
  | @trans l₁ l₂ l₃ h₁₂ _ ih₁ ih₂ =>
    have hnd₂ := nodup_map_of_perm h₁₂ hnd
    -- the middle order succeeds too, since its machines agree with the first
    have hm := phase2_perm_from (c := c) (e := e) h₁₂ hnd ms
    have hs : (machinesAfter (phase2 sys c e l₂ ms)).isSome := by
      rw [← hm]; simp [machinesAfter, h, Except.toOption]
    obtain ⟨r₂, h₂⟩ := phase2_ok_iff.mpr hs
    exact (ih₁ hnd ms h h₂).trans (ih₂ hnd₂ ms h₂ h')

/-- **The emitted blocks do not depend on the order of the winners** beyond a permutation, when
phase 2 succeeds in both orders. -/
theorem phase2_perm_emitted {sys : Sys} {c : Cfg} {e : Entry}
    {ws ws' : List (Winner sys)} (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup)
    {r r' : List MState × Emitted}
    (h : phase2 sys c e ws c.machines = .ok r) (h' : phase2 sys c e ws' c.machines = .ok r') :
    r.2.Perm r'.2 :=
  phase2_perm_emitted_from hp hnd c.machines h h'

/-! ### The winners of a step are on distinct machines -/

theorem finList_nodup : (n : Nat) → (finList n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [finList_succ]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_map, not_exists, not_and]
      intro x _ h; exact absurd h (Fin.succ_ne_zero x)
    · exact List.pairwise_map.mpr ((finList_nodup n).imp fun h e => h (Fin.succ_inj.mp e))

theorem choose_mach {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    {m : Fin sys.sig.machines} {w : Winner sys}
    (h : choose sys act c e m = .ok (some w)) : w.mach = m := by
  unfold choose at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
    · cases h; rfl

theorem winnersOf_sublist {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry} :
    (ms : List (Fin sys.sig.machines)) → (ws : List (Winner sys)) →
    winnersOf sys act c e ms = .ok ws → (ws.map (·.mach)).Sublist ms
  | [], ws, h => by simp [winnersOf] at h; subst h; simp
  | m :: ms, ws, h => by
    simp only [winnersOf] at h
    split at h
    · cases h
    · rename_i w hw
      split at h
      · cases h
      · rename_i ws' hws
        have ih := winnersOf_sublist ms ws' hws
        cases h
        cases w with
        | none => exact ih.cons m
        | some w =>
          simp only [List.map_cons, choose_mach hw]
          exact ih.cons_cons m

/-- **The winners of a step are on distinct machines**, so `phase2_perm` and `phase2_perm_emitted`
apply to the winners every step computes. -/
theorem winners_nodup {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    {ws : List (Winner sys)} (h : winners sys act c e = .ok ws) : (ws.map (·.mach)).Nodup := by
  rw [winners_eq] at h
  exact ((winnersOf_sublist _ ws h).trans (List.filter_sublist.trans List.filter_sublist)).nodup (finList_nodup _)

/-! ### The whole delivery does not depend on the order of the winners -/

/-- The blocks phase 2 returns are tagged with the winners' machines, in firing order. -/
theorem phase2_keys {sys : Sys} {c : Cfg} {e : Entry} :
    (ws : List (Winner sys)) → (ms : List MState) → (r : List MState × Emitted) →
    phase2 sys c e ws ms = .ok r → r.2.map (·.1) = ws.map (·.mach.val)
  | [], ms, r, h => by
    simp only [phase2] at h; cases h; rfl
  | w :: ws, ms, r, h => by
    simp only [phase2] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hr
          cases h
          simp only [List.map_cons]
          rw [phase2_keys ws _ _ hr]

/-- With distinct tags, the block of each machine does not depend on the order of the blocks. -/
theorem blockOf_perm {bs bs' : Emitted} (hp : bs.Perm bs') (hnd : (bs.map (·.1)).Nodup)
    (m : Nat) : blockOf m bs = blockOf m bs' := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    obtain ⟨i, out⟩ := x
    simp only [blockOf]
    rw [ih (List.nodup_cons.mp hnd).2]
  | swap x y l =>
    obtain ⟨i, out⟩ := x
    obtain ⟨j, out'⟩ := y
    have hne : j ≠ i := by
      have := (List.nodup_cons.mp hnd).1
      intro heq; apply this; simp [heq]
    simp only [blockOf]
    by_cases hj : j = m
    · by_cases hi : i = m
      · exact absurd (hj.trans hi.symm) hne
      · simp [hj, hi]
    · simp [hj]
  | trans h₁₂ _ ih₁ ih₂ =>
    exact (ih₁ hnd).trans (ih₂ ((h₁₂.map (·.1)).nodup hnd))

/-- Two results lead to the same state when they are both errors or the same configuration. -/
theorem outcome_eq_of_toOption {m : List Bool} {d : Cfg} {r r' : Except Err Cfg}
    (h : r.toOption = r'.toOption) : outcome m d r = outcome m d r' := by
  cases r <;> cases r' <;> simp_all [Except.toOption, outcome]

theorem duplicate_toOption {act : List (Nat × Fault)} {e : Entry} {att : Nat}
    {r r' : Except Err Cfg} (h : r.toOption = r'.toOption) :
    (duplicate act e att r).toOption = (duplicate act e att r').toOption := by
  cases r <;> cases r' <;> simp_all [Except.toOption, duplicate]

/-- The configuration after phase 2 does not depend on the order of the winners it fires. -/
theorem afterPhase2_perm {sys : Sys} {c0 : Cfg} {e : Entry} {ws ws' : List (Winner sys)}
    (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup) :
    (afterPhase2 sys c0 (phase2 sys c0 e ws' c0.machines)).toOption =
      (afterPhase2 sys c0 (phase2 sys c0 e ws c0.machines)).toOption := by
  have hm := phase2_perm (c := c0) (e := e) hp hnd
  cases h : phase2 sys c0 e ws c0.machines with
  | error err =>
    cases h' : phase2 sys c0 e ws' c0.machines with
    | error err' => rfl
    | ok r' => rw [h, h'] at hm; simp [Except.toOption] at hm
  | ok r =>
    cases h' : phase2 sys c0 e ws' c0.machines with
    | error err' => rw [h, h'] at hm; simp [Except.toOption] at hm
    | ok r' =>
      obtain ⟨ms, bs⟩ := r
      obtain ⟨ms', bs'⟩ := r'
      rw [h, h'] at hm
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at hm
      have hb : bs.Perm bs' := phase2_perm_emitted hp hnd h h'
      have hk : (bs.map (·.1)).Nodup := by
        rw [phase2_keys ws _ _ h]
        exact List.pairwise_map.mpr
          ((List.pairwise_map.mp hnd).imp fun hne heq => hne (Fin.ext heq))
      have hio : inMachineOrder sys.sig.machines bs' = inMachineOrder sys.sig.machines bs := by
        simp only [inMachineOrder]
        congr 1
        funext m
        exact (blockOf_perm hb hk m).symm
      have ht : ∀ x, isTimerOf (touchedOf bs') x = isTimerOf (touchedOf bs) x := by
        intro x
        have hp' : (touchedOf bs).Perm (touchedOf bs') := hb.flatMap_right _
        unfold isTimerOf
        split
        · simp only [decide_eq_decide]; exact hp'.mem_iff.symm
        · rfl
      have hf : c0.pending.filter (fun x => !isTimerOf (touchedOf bs') x) =
          c0.pending.filter (fun x => !isTimerOf (touchedOf bs) x) :=
        List.filter_congr (fun x _ => by rw [ht x])
      simp only [afterPhase2, Cfg.commit, hm, hio, hf]

/-- With phase 2 succeeding for two orders of the same winners, the commits and the operations
are equal. -/
theorem commit_perm {sys : Sys} {c0 : Cfg} {e : Entry} {ws ws' : List (Winner sys)}
    (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup) {ms ms' : List MState} {bs bs' : Emitted}
    (h : phase2 sys c0 e ws c0.machines = .ok (ms, bs))
    (h' : phase2 sys c0 e ws' c0.machines = .ok (ms', bs')) :
    c0.commit sys.sig.machines ms' bs' = c0.commit sys.sig.machines ms bs ∧
      inMachineOrder sys.sig.machines bs' = inMachineOrder sys.sig.machines bs := by
  have hm := phase2_perm (c := c0) (e := e) hp hnd
  rw [h, h'] at hm
  simp only [machinesAfter, Except.toOption, Option.map_some, Option.some.injEq] at hm
  have hb : bs.Perm bs' := phase2_perm_emitted hp hnd h h'
  have hk : (bs.map (·.1)).Nodup := by
    rw [phase2_keys ws _ _ h]
    exact List.pairwise_map.mpr
      ((List.pairwise_map.mp hnd).imp fun hne heq => hne (Fin.ext heq))
  have hio : inMachineOrder sys.sig.machines bs' = inMachineOrder sys.sig.machines bs := by
    simp only [inMachineOrder]
    congr 1
    funext m
    exact (blockOf_perm hb hk m).symm
  have ht : ∀ x, isTimerOf (touchedOf bs') x = isTimerOf (touchedOf bs) x := by
    intro x
    have hp' : (touchedOf bs).Perm (touchedOf bs') := hb.flatMap_right _
    unfold isTimerOf
    split
    · simp only [decide_eq_decide]; exact hp'.mem_iff.symm
    · rfl
  have hf : c0.pending.filter (fun x => !isTimerOf (touchedOf bs') x) =
      c0.pending.filter (fun x => !isTimerOf (touchedOf bs) x) :=
    List.filter_congr (fun x _ => by rw [ht x])
  refine ⟨?_, hio⟩
  simp only [Cfg.commit, hm, hf]

/-- The rest of a delivery after phase 2 does not depend on the order of the winners. -/
theorem afterP2_perm {sys : Sys} {c0 : Cfg} {e : Entry} {ws ws' : List (Winner sys)}
    (hp : ws.Perm ws') (hnd : (ws.map (·.mach)).Nodup) (act : List (Nat × Fault)) (att : Nat)
    (wds : List Nat) (mask : List Bool) (d : Cfg) :
    (match phase2 sys c0 e ws' c0.machines with
      | .error err => if wds = [] then some (Except.error err) else none
      | .ok (ms, bs) => (settleFill sys (c0.commit sys.sig.machines ms bs) (inMachineOrder sys.sig.machines bs) wds).map
          (duplicate act e att)).map (outcome mask d) =
    (match phase2 sys c0 e ws c0.machines with
      | .error err => if wds = [] then some (Except.error err) else none
      | .ok (ms, bs) => (settleFill sys (c0.commit sys.sig.machines ms bs) (inMachineOrder sys.sig.machines bs) wds).map
          (duplicate act e att)).map (outcome mask d) := by
  have hm := phase2_perm (c := c0) (e := e) hp hnd
  cases h : phase2 sys c0 e ws c0.machines with
  | error err =>
    cases h' : phase2 sys c0 e ws' c0.machines with
    | error err' =>
      simp only []
      split <;> simp [outcome]
    | ok r' => rw [h, h'] at hm; simp [machinesAfter, Except.toOption] at hm
  | ok r =>
    cases h' : phase2 sys c0 e ws' c0.machines with
    | error err' => rw [h, h'] at hm; simp [machinesAfter, Except.toOption] at hm
    | ok r' =>
      obtain ⟨ms, bs⟩ := r
      obtain ⟨ms', bs'⟩ := r'
      obtain ⟨hc, ho⟩ := commit_perm hp hnd h h'
      simp only [hc, ho]

/-- **The delivery does not depend on the order of the winners.** Firing the winners a step
computes in any order `σ` chooses (any permutation, per configuration and entry) leads to the same
state as `deliverAt`: the same configuration (time, machines, pending list, attempt counts and
world all equal), or the error state in both, under every fault mask and with every world draws.
Which error is reported may depend on the order. Winners are instances (machines), and aggregates
over instances and resources are read from the start-of-step snapshot, so the statement covers
counted instances, aggregates, resources and replies: the operations phase 2 produces are applied
in machine order whatever the order of the winners. -/
theorem deliver_perm (sys : Sys) (σ : Cfg → Entry → List (Winner sys) → List (Winner sys))
    (hσ : ∀ c e ws, (σ c e ws).Perm ws) (mask : List Bool) (c : Cfg) (k : Nat) (wds : List Nat) :
    (deliverWith sys (fun c e ws ms => phase2 sys c e (σ c e ws) ms) mask c k wds).map (outcome mask c) =
      (deliverAt sys mask c k wds).map (outcome mask c) := by
  rw [deliverAt_eq]; unfold deliverWith
  cases c.pending[k]? with
  | none => rfl
  | some e =>
    simp only []
    split
    · split
      · cases routeOf sys c e (wds.take (sys.nR c e)) with
        | none => rfl
        | some r =>
          cases r with
          | error x => rfl
          | ok x =>
            obtain ⟨c1, e1, wr⟩ := x
            by_cases hwr : wr = []
            rotate_left
            · simp only [hwr, if_false]
            subst hwr
            simp only [if_true]
            unfold deliverEvent
            simp only []
            by_cases hdr : ((sys.active mask).any fun p => p.snd.hits [FKind.drop, FKind.lose] e1.event
                (c1.attemptsOf e1.event + 1) e1.time) = true
            · rw [if_pos hdr, if_pos hdr]
            · rw [if_neg hdr, if_neg hdr]
              cases List.find? (fun p => p.snd.hits [FKind.delay, FKind.retry] e1.event (c1.attemptsOf e1.event + 1) e1.time &&
                  !e1.done.contains p.fst) (sys.active mask) with
              | some p => rfl
              | none =>
                simp only []
                cases hw : winners sys (sys.active mask) (c1.popP (sys.active mask) sys.sig.machines k e1) e1 with
                | error err => rfl
                | ok ws => exact afterP2_perm (hσ _ _ ws).symm (winners_nodup hw) _ _ _ mask c
      · rfl
    · rfl


/-! ### A targeted entry is delivered only to its target -/

theorem winnersOf_mach {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry} :
    (ms : List (Fin sys.sig.machines)) → {ws : List (Winner sys)} →
    winnersOf sys act c e ms = .ok ws → ∀ w ∈ ws, w.mach ∈ ms
  | [], ws, h => by
    simp only [winnersOf] at h; cases h; intro w hw; simp at hw
  | m :: ms, ws, h => by
    simp only [winnersOf] at h
    split at h
    · cases h
    · rename_i w0 hc
      split at h
      · cases h
      · rename_i ws0 hrest
        have ih := winnersOf_mach ms hrest
        cases w0 with
        | none =>
          simp only [Except.ok.injEq] at h; subst h
          intro w hw; exact List.mem_cons_of_mem _ (ih w hw)
        | some w1 =>
          simp only [Except.ok.injEq] at h; subst h
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · have : w.mach = m := by
              simp only [choose] at hc
              split at hc
              · cases hc
              · split at hc
                · cases hc
                · cases hc
                · cases hc; rfl
            rw [this]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih w hw)

theorem winners_target {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry} {i : Nat}
    {ws : List (Winner sys)} (h : winners sys act c e = .ok ws) (ht : e.target = some i) :
    ∀ w ∈ ws, w.mach.val = i := by
  intro w hw
  rw [winners_eq] at h
  have := winnersOf_mach _ h w hw
  simp only [addressed, List.mem_filter, ht, Option.all_some, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.2.1.symm

theorem phase2_get {sys : Sys} {c : Cfg} {e : Entry} {j : Nat} :
    (ws : List (Winner sys)) → (ms : List MState) → {ms' : List MState} → {bs : Emitted} →
    phase2 sys c e ws ms = .ok (ms', bs) → (∀ w ∈ ws, w.mach.val ≠ j) → ms'[j]? = ms[j]?
  | [], ms, ms', bs, h, _ => by simp only [phase2] at h; cases h; rfl
  | w :: ws, ms, ms', bs, h, hj => by
    simp only [phase2] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i own _ st out _ ms2 outs hrec
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          rw [phase2_get ws _ hrec (fun x hx => hj x (List.mem_cons_of_mem _ hx))]
          exact List.getElem?_set_ne (fun h => hj w List.mem_cons_self h)

end Exegra.Core.Behav
