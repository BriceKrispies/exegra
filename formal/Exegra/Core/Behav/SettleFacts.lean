import Exegra.Core.Behav.OrderIndep

/-! Facts about settling the world, and the forms of a delivery. -/

namespace Exegra.Core.Behav

/-! ### Facts about settling -/

/-- An error of the world: a time or service time at or beyond `2^53`, or a release of more units
than held. -/
def Err.IsWorld (err : Err) : Prop :=
  err = .timeBound ∨ (∃ r, err = .serviceBound r ∨ err = .scaleBound r) ∨ ∃ r m c n h, err = .release r m c n h

/-- An action settling at `now` can take: an inserted entry is at `now` or later, and below `2^53`
when `now` is; a failure is an error of the world. -/
def ActOK (now : Nat) : Act → Prop
  | .ins _ _ _ e => now ≤ e.time ∧ (now < timeLimit → e.time < timeLimit)
  | .put e => now ≤ e.time ∧ (now < timeLimit → e.time < timeLimit)
  | .fail err => err.IsWorld
  | .inst _ => False
  | _ => True

/-- An action of a world step: one settling can take, or an operation on an instance. -/
def ActOKW (now : Nat) (a : Act) : Prop := ActOK now a ∨ a.isInst = true

theorem noInst_of_ok {now : Nat} {acts : List Act} (h : ∀ a ∈ acts, ActOK now a) :
    ∀ a ∈ acts, a.isInst = false := by
  intro a ha
  have := h a ha
  cases a <;> simp_all [Act.isInst, ActOK]

theorem releasesOf_ok {now ri : Nat} : (rels : List (Nat × Nat × Nat)) → (s : RSt) → (acts : List Act) →
    (∀ a ∈ acts, ActOK now a) → ∀ a ∈ (releasesOf ri rels s acts).2.1, ActOK now a
  | [], s, acts, h => by simpa [releasesOf] using h
  | (m, c, n) :: rest, s, acts, h => by
    simp only [releasesOf]
    split
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · simp only [List.mem_singleton] at ha; subst ha
        exact Or.inr (Or.inr ⟨_, _, _, _, _, rfl⟩)
    · refine releasesOf_ok rest _ _ (fun a ha => ?_)
      rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · simp only [List.mem_singleton] at ha; subst ha; trivial

theorem enqueuesOf_ok {now ri : Nat} {d : Res.ResourceDecl} :
    (reqs : List (Nat × Nat × Nat × Res.ReqKind × RInfo)) → (s : RSt) → (k : Nat) → (acts : List Act) →
    (∀ a ∈ acts, ActOK now a) → ∀ a ∈ (enqueuesOf now ri d reqs s k acts).2.2.1, ActOK now a
  | [], s, k, acts, h => by simpa [enqueuesOf] using h
  | (m, c, n, kind, info) :: rest, s, k, acts, h => by
    have h1 : ∀ a ∈ acts ++ [Act.note (.enqueued ri { id := k, owner := m, cls := c, units := n, since := now, kind := kind, info := info })], ActOK now a := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · simp only [List.mem_singleton] at ha; subst ha; trivial
    simp only [enqueuesOf]
    split
    · refine enqueuesOf_ok rest _ _ _ (fun a ha => ?_)
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact h a ha
        · simp only [List.mem_singleton] at ha; subst ha; trivial
      · unfold neverActs at ha
        split at ha
        · simp only [List.mem_singleton] at ha; subst ha; exact ⟨Nat.le_refl _, id⟩
        · simp at ha
    split
    · split
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact h1 a ha
        · simp only [List.mem_singleton] at ha; subst ha; exact Or.inl rfl
      · rename_i mw _ hlt
        refine enqueuesOf_ok rest _ _ _ (fun a ha => ?_)
        rcases List.mem_append.mp ha with ha | ha
        · exact h1 a ha
        · simp only [List.mem_singleton] at ha; subst ha
          exact ⟨Nat.le_add_right _ _, fun _ => Nat.lt_of_not_le hlt⟩
    · exact enqueuesOf_ok rest _ _ _ h1

theorem answerEntry_time (now : Nat) (d : Res.ResourceDecl) (r : RReq) (ev : Nat) (extra : List (String × Val)) :
    (answerEntry now d r ev extra).time = now := rfl

theorem grantsOf_ok {fs : List Fault} {now ri : Nat} {d : Res.ResourceDecl} :
    (outs : List (Res.Out Nat RInfo)) → ∀ a ∈ grantsOf fs now ri d outs, ActOK now a
  | [] => by simp [grantsOf]
  | .granted r occ :: rest => by
    simp only [grantsOf]
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ((rfl | ha) | rfl) | ha
    · trivial
    · split at ha
      · split at ha
        · simp only [List.mem_singleton] at ha; subst ha; exact Or.inr (Or.inl ⟨_, Or.inr rfl⟩)
        · simp only [List.mem_singleton] at ha; subst ha; trivial
      · simp only [List.mem_singleton] at ha; subst ha
        exact ⟨Nat.le_refl _, id⟩
    · trivial
    · exact grantsOf_ok rest a ha
  | .refused _ _ :: rest => by simp only [grantsOf]; exact grantsOf_ok rest
  | .dropped _ :: rest => by simp only [grantsOf]; exact grantsOf_ok rest

theorem removedOf_ok {now ri : Nat} {d : Res.ResourceDecl} :
    (rs : List RReq) → ∀ a ∈ removedOf now ri d rs, ActOK now a
  | [] => by simp [removedOf]
  | r :: rest => by
    simp only [removedOf]
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ((rfl | ha) | rfl) | ha
    · trivial
    · split at ha
      · simp only [List.mem_singleton] at ha; subst ha
        exact ⟨Nat.le_refl _, id⟩
      · simp at ha
    · trivial
    · exact removedOf_ok rest a ha

theorem settleOne_ok {fs : List Fault} {now ri : Nat} {d : Res.ResourceDecl} {ops : List (Nat × WOp)} {w : World} :
    ∀ a ∈ (settleOne fs now ri d ops w).2.1, ActOK now a := by
  unfold settleOne
  split
  · simp
  · simp only []
    have h0 : ∀ a ∈ ([] : List Act), ActOK now a := by simp
    split
    · exact releasesOf_ok _ _ _ h0
    · split
      · exact enqueuesOf_ok _ _ _ _ (releasesOf_ok _ _ _ h0)
      · intro a ha
        simp only [List.mem_append] at ha
        rcases ha with (ha | ha) | ha
        · exact enqueuesOf_ok _ _ _ _ (releasesOf_ok _ _ _ h0) a ha
        · exact grantsOf_ok _ a ha
        · exact removedOf_ok _ a ha

theorem settleAll_ok {fs : List Fault} {now : Nat} {ops : List (Nat × WOp)} {touched : List Nat} :
    (rs : List (Nat × Res.ResourceDecl)) → (w : World) → (acts : List Act) →
    (∀ a ∈ acts, ActOK now a) → ∀ a ∈ (settleAll fs now ops touched rs w acts).2, ActOK now a
  | [], w, acts, h => by simpa [settleAll] using h
  | (ri, d) :: rest, w, acts, h => by
    simp only [settleAll]
    split
    · split
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact h a ha
        · exact settleOne_ok a ha
      · refine settleAll_ok rest _ _ (fun a ha => ?_)
        rcases List.mem_append.mp ha with ha | ha
        · exact h a ha
        · exact settleOne_ok a ha
    · exact settleAll_ok rest w acts h

theorem settle_ok (sys : Sys) (now : Nat) (ops : List (Nat × WOp)) (touched : List Nat) (w : World) :
    ∀ a ∈ (settle sys now ops touched w).2, ActOK now a :=
  settleAll_ok _ _ _ (by simp)

theorem startOf_ok {L : Link} {li : Nat} {k : Option Nat} {m : Msg} {now : Nat} {w : World} :
    ∀ a ∈ (startOf L li k m now w).2.1, ActOK now a := by
  unfold startOf
  simp only []
  split
  · intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact Or.inl rfl
  · rename_i hlt
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨Nat.le_add_right _ _, fun _ => Nat.lt_of_not_le hlt⟩
    · trivial

theorem sendOne_ok {L : Link} {li : Nat} {fan : Bool} {k : Option Nat} {m : Msg} {now : Nat} {w : World} :
    ∀ a ∈ (sendOne L li fan k m now w).2.1, ActOK now a := by
  unfold sendOne
  split
  · intro a ha; simp only [List.mem_singleton] at ha; subst ha; trivial
  · simp only []
    split
    · exact startOf_ok
    · intro a ha
      simp only [List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | ⟨x, _, rfl⟩ <;> trivial

theorem sendTo_ok {L : Link} {li : Nat} {fan : Bool} {now : Nat} {m : Msg} :
    (rs : List (Option Nat × Option Nat)) → (w : World) → (acts : List Act) → (∀ a ∈ acts, ActOK now a) →
    ∀ a ∈ (sendTo L li fan now m rs w acts).2.1, ActOK now a
  | [], w, acts, h => by simpa [sendTo] using h
  | (k, tg) :: rest, w, acts, h => by
    simp only [sendTo]
    have h1 : ∀ a ∈ acts ++ (sendOne L li fan k { m with target := tg } now w).2.1, ActOK now a := by
      intro a ha; rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · exact sendOne_ok a ha
    split
    · exact h1
    · exact sendTo_ok rest _ _ h1

theorem outActs_ok {links : List Link} {now : Nat} {ms : List MState} : (outs : List Entry) →
    (∀ x ∈ outs, x.kind = .event → now ≤ x.time ∧ x.time < timeLimit) → (w : World) → (acts : List Act) →
    (∀ a ∈ acts, ActOK now a) → ∀ a ∈ (outActs links now ms outs w acts).2, ActOK now a
  | [], _, w, acts, h => by simpa [outActs] using h
  | x :: xs, hx, w, acts, h => by
    have hx' : ∀ y ∈ xs, y.kind = .event → now ≤ y.time ∧ y.time < timeLimit :=
      fun y hy => hx y (List.mem_cons_of_mem _ hy)
    simp only [outActs]
    split
    · rename_i hk
      refine outActs_ok xs hx' _ _ (fun a ha => ?_)
      rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · simp only [List.mem_singleton] at ha; subst ha
        obtain ⟨h1, h2⟩ := hx x List.mem_cons_self hk
        exact ⟨h1, fun _ => h2⟩
    · split
      · exact outActs_ok xs hx' _ _ h
      · split
        · exact sendTo_ok _ _ _ h
        · exact outActs_ok xs hx' _ _ (sendTo_ok _ _ _ h)
    · exact outActs_ok xs hx' _ _ h

theorem settleOut_ok (sys : Sys) (now : Nat) (ms : List MState) (outs : List Entry) (w : World)
    (hx : ∀ x ∈ outs, x.kind = .event → now ≤ x.time ∧ x.time < timeLimit) :
    ∀ a ∈ (settleOut sys now ms outs w).2, ActOK now a := by
  unfold settleOut
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact outActs_ok outs hx _ _ (by simp) a ha
  · exact settle_ok _ _ _ _ _ a ha

theorem worldStepR_ok (sys : Sys) (c0 : Cfg) (e : Entry) : ∀ a ∈ (worldStepR sys c0 e).2, ActOK c0.time a := by
  unfold worldStepR
  split
  · split
    · intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with (rfl | rfl) | ha
      · exact ⟨Nat.le_refl _, id⟩
      · trivial
      · exact settle_ok _ _ _ _ _ a ha
    · simp
  · split
    · split
      · simp
      · intro a ha
        simp only [List.mem_append] at ha
        rcases ha with (ha | ha) | ha
        · split at ha
          · simp only [List.mem_singleton] at ha; subst ha; exact ⟨Nat.le_refl _, id⟩
          · simp at ha
        · simp only [List.mem_singleton] at ha; subst ha; trivial
        · exact settle_ok _ _ _ _ _ a ha
    · simp
  · split
    · simp
    · split
      · simp only []
        split
        · exact settle_ok _ _ _ _ _
        · simp
      · simp
  · split
    · simp
    · dsimp only
      split
      · simp
      · split
        · intro a ha
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with (rfl | rfl) | ha
          · trivial
          · trivial
          · exact startOf_ok a ha
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> trivial
  · simp

theorem instActs_inst (sys : Sys) (e : Entry) : ∀ a ∈ sys.instActs e, a.isInst = true := by
  unfold Sys.instActs
  repeat' split
  all_goals simp [Act.isInst]

theorem worldStep_ok (sys : Sys) (c0 : Cfg) (e : Entry) : ∀ a ∈ (worldStep sys c0 e).2, ActOKW c0.time a := by
  intro a ha
  simp only [worldStep, List.mem_append] at ha
  rcases ha with ha | ha
  · exact Or.inl (worldStepR_ok _ _ _ a ha)
  · exact Or.inr (instActs_inst _ _ a ha)

/-- An operation on an instance of a world step is one of the entry's instance operations. -/
theorem worldStep_inst {sys : Sys} {c0 : Cfg} {e : Entry} {a : Act} (ha : a ∈ (worldStep sys c0 e).2)
    (hi : a.isInst = true) : a ∈ sys.instActs e := by
  simp only [worldStep, List.mem_append] at ha
  rcases ha with ha | ha
  · have := noInst_of_ok (worldStepR_ok sys c0 e) a ha
    rw [this] at hi; cases hi
  · exact ha

/-- A world entry addressed to machine `i` changes no other machine. -/
theorem worldStep_touches {sys : Sys} {c0 : Cfg} {e : Entry} {i : Nat} (ht : e.target = some i) {a : Act}
    (ha : a ∈ (worldStep sys c0 e).2) (j : Nat) (hj : j ≠ i) : a.touches j = false := by
  by_cases hi : a.isInst = true
  · have hm := worldStep_inst ha hi
    unfold Sys.instActs at hm
    revert hm
    split
    · split
      · simp
      · split
        · simp
        · split
          · rename_i hc; simp [ht] at hc
          · simp
    · split
      · rename_i f m _ ht'
        rw [ht] at ht'; cases ht'
        split
        · split
          · split
            · intro hm; simp only [List.mem_singleton] at hm; subst hm
              simp only [Act.touches, beq_eq_false_iff_ne]; exact fun h => hj h.symm
            · simp
          · simp
        · simp
      · simp
    · simp
  · exact touches_of_noInst (by simpa using hi) j

/-- A failing fill fails with an error of the world. -/
theorem fill_err : {c : Cfg} → {acts : List Act} → {ds : List Nat} → {err : Err} →
    fill c acts ds = .error err → (∀ a ∈ acts, ActOKW c.time a) → err.IsWorld
  | c, [], ds, err, h, _ => by simp [fill] at h
  | c, .inst o :: as, ds, err, h, ha => by
    simp only [fill] at h
    split at h
    · rename_i e1 h1; cases h; rw [instOp_err h1]; exact Or.inl rfl
    · rename_i c1 h1
      have ht := (instOp_core h1).1
      exact fill_err h (fun a h' => by rw [ht]; exact ha a (List.mem_cons_of_mem _ h'))
  | c, .ins _ _ _ e :: as, ds, err, h, ha => by
    simp only [fill] at h
    exact fill_err h (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, .hole ri r dm waited num den :: as, ds, err, h, ha => by
    simp only [fill] at h
    split at h
    · cases h; exact Or.inr (Or.inl ⟨_, Or.inl rfl⟩)
    · split at h
      · cases h; exact Or.inl rfl
      · exact fill_err h (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, .rm ri rid :: as, ds, err, h, ha => by
    simp only [fill] at h
    exact fill_err h (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, .note _ :: as, ds, err, h, ha => by
    simp only [fill] at h
    exact fill_err h (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, .fail e :: as, ds, err, h, ha => by
    simp only [fill] at h; cases h
    rcases ha _ List.mem_cons_self with h | h
    · exact h
    · simp [Act.isInst] at h
  | c, .put e :: as, ds, err, h, ha => by
    simp only [fill] at h
    exact fill_err h (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, .prop l k ord _ m :: as, ds, err, h, ha => by
    simp only [fill] at h
    split at h
    · cases h; exact Or.inl rfl
    · exact fill_err h (fun a h' => ha a (List.mem_cons_of_mem _ h'))

theorem Err.IsWorld.ne_shape {err : Err} (h : err.IsWorld) : err ≠ .shape := by
  rcases h with rfl | ⟨_, rfl | rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> intro h <;> cases h

theorem Err.IsWorld.ne_sort {err : Err} (h : err.IsWorld) : err ≠ .sort := by
  rcases h with rfl | ⟨_, rfl | rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> intro h <;> cases h

/-- The entries a transition emits are at the snapshot's time or later, and below `2^53`. -/
theorem runEffects_times {S : Sig} {me : Fin S.machines} {c : Cfg} {e : Entry} :
    (effs : List (Effect S me)) → (own : MState) → (r : MState × Out) →
    runEffects c e effs own = .ok r → ∀ x ∈ r.2.1, x.kind = .event → c.time ≤ x.time ∧ x.time < timeLimit
  | [], own, r, h => by simp only [runEffects] at h; cases h; simp
  | .set v rhs :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · exact runEffects_times rest _ r h
        · cases h
  | .emit ev after pl :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i st outs tn hr
          cases h
          intro x hx hk
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨Nat.le_add_right _ _, Nat.lt_of_not_le hl⟩
          · exact runEffects_times rest own (st, outs, tn) hr x hx hk
  | .timer n after ev pl :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i st outs tn hr
          cases h
          intro x hx hk
          have ih := runEffects_times rest own (st, outs, tn) hr
          split at hx
          · exact ih x hx hk
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨Nat.le_add_right _ _, Nat.lt_of_not_le hl⟩
            · exact ih x hx hk
  | .cancel n :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · rename_i st outs tn hr
      cases h
      exact runEffects_times rest own (st, outs, tn) hr
  | .reply ev after pl :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i st outs tn hr
            cases h
            intro x hx hk
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨Nat.le_add_right _ _, Nat.lt_of_not_le hl⟩
            · exact runEffects_times rest own (st, outs, tn) hr x hx hk
  | .request _ _ _ _ _ _ _ _ _ pl :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i st outs tn hr
          cases h
          intro x hx hk
          rcases List.mem_cons.mp hx with rfl | hx
          · simp [opEntry] at hk
          · exact runEffects_times rest own (st, outs, tn) hr x hx hk
  | .release _ _ _ _ :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i st outs tn hr
        cases h
        intro x hx hk
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [opEntry] at hk
        · exact runEffects_times rest own (st, outs, tn) hr x hx hk
  | .send _ _ _ _ _ _ _ :: rest, own, r, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i st outs tn hr
            cases h
            intro x hx hk
            rcases List.mem_cons.mp hx with rfl | hx
            · simp [sendEntry] at hk
            · exact runEffects_times rest own (st, outs, tn) hr x hx hk

theorem phase2_times {sys : Sys} {c : Cfg} {e : Entry} :
    (ws : List (Winner sys)) → (ms : List MState) → (r : List MState × Emitted) →
    phase2 sys c e ws ms = .ok r → ∀ b ∈ r.2, ∀ x ∈ b.2.1, x.kind = .event → c.time ≤ x.time ∧ x.time < timeLimit
  | [], ms, r, h => by simp only [phase2] at h; cases h; simp
  | w :: ws, ms, r, h => by
    simp only [phase2] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i st out hf
        split at h
        · cases h
        · rename_i ms' outs hr
          cases h
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · simp only [fireOne] at hf
            split at hf
            · cases hf
            · rename_i st' out' hre
              cases hf
              exact runEffects_times _ _ (st', out) hre
          · exact phase2_times ws _ (ms', outs) hr b hb

theorem blockOf_mem {x : Entry} {m : Nat} : (bs : Emitted) → x ∈ blockOf m bs → ∃ b ∈ bs, x ∈ b.2.1
  | [], h => by simp [blockOf] at h
  | (i, out) :: bs, h => by
    simp only [blockOf] at h
    split at h
    · exact ⟨(i, out), List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hx⟩ := blockOf_mem bs h
      exact ⟨b, List.mem_cons_of_mem _ hb, hx⟩

theorem inMachineOrder_mem {x : Entry} {n : Nat} {bs : Emitted} (h : x ∈ inMachineOrder n bs) :
    ∃ b ∈ bs, x ∈ b.2.1 := by
  simp only [inMachineOrder, List.mem_flatMap] at h
  obtain ⟨m, _, hx⟩ := h
  exact blockOf_mem bs hx

theorem phase2_out_times {sys : Sys} {c : Cfg} {e : Entry} {ws : List (Winner sys)} {ms0 ms : List MState}
    {bs : Emitted} (hp : phase2 sys c e ws ms0 = .ok (ms, bs)) (n : Nat) :
    ∀ x ∈ inMachineOrder n bs, x.kind = .event → c.time ≤ x.time ∧ x.time < timeLimit := by
  intro x hx hk
  obtain ⟨b, hb, hx⟩ := inMachineOrder_mem hx
  exact phase2_times _ _ _ hp b hb x hx hk

/-! ### The forms of a delivery -/

/-- **A targeted entry (reply, timer) is delivered only to its target instance**: no other
machine changes in a step that delivers an entry with target `i`. -/
theorem target_only {sys : Sys} {m : List Bool} {c c' : Cfg} {l : Label} {i : Nat}
    (h : Step sys m c l (.run m c')) (ht : l.entry.target = some i) :
    ∀ j, j ≠ i → c'.machines[j]? = c.machines[j]? := by
  intro j hj
  have hr0 := routeOf_target (sys := sys) (c := c) (e := l.entry) (ds := l.wdraws.take (sys.nR c l.entry))
    (by simp [ht])
  cases h with
  | drop _ _ _ hro =>
    rw [hr0] at hro; simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hro
    obtain ⟨rfl, -, -⟩ := hro; rfl
  | delay _ _ _ hro =>
    rw [hr0] at hro; simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hro
    obtain ⟨rfl, -, -⟩ := hro; rfl
  | @deliverOk c1 e1 ws ms bs w acts c2 c'' _ _ _ hro _ _ hw hp hs _ hfill hdup =>
    rw [hr0] at hro; simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hro
    obtain ⟨rfl, rfl, -⟩ := hro
    have hok : ∀ a ∈ acts, ActOK ((c.popEP (sys.active m) sys.sig.machines l.entry l.entry).commit sys.sig.machines ms bs).time a := by
      have := settleOut_ok sys ((c.popEP (sys.active m) sys.sig.machines l.entry l.entry).commit sys.sig.machines ms bs).time
        ((c.popEP (sys.active m) sys.sig.machines l.entry l.entry).commit sys.sig.machines ms bs).machines (inMachineOrder sys.sig.machines bs)
        ((c.popEP (sys.active m) sys.sig.machines l.entry l.entry).commit sys.sig.machines ms bs).world (phase2_out_times hp _)
      rw [hs] at this; exact this
    have hms := phase2_get _ _ hp (fun w hw' => by
      rw [winners_target hw ht w hw']; exact fun h => hj h.symm)
    have hc : ∀ cc : Cfg, ∀ cc', (Dup (sys.active m) l.entry (c.attemptsOf l.entry.event + 1) cc cc') →
        cc'.machines = cc.machines := by
      intro cc cc' hd
      cases hd <;> rfl
    rw [hc _ _ hdup, fill_untouched hfill j (fun a ha => touches_of_noInst (noInst_of_ok hok a ha) j)]
    exact hms
  | worldOk _ _ _ hws _ hfill =>
    rw [fill_untouched hfill j (fun a ha => worldStep_touches ht (by rw [hws]; exact ha) j hj)]; rfl

/-- **What a successful delivery can produce**: the delivered entry `e` has minimal time and is not
after `stopAt`. For an event entry, the new configuration is `c` with `e` popped (a drop), plus a
later copy of `e` (a delay), or the commit of phase 2's result with the world settled, possibly
plus a later copy of `e` (a duplicate). For an entry of the world, it is the world's step. -/
theorem deliver_ok_form {sys : Sys} {mask : List Bool} {c c' : Cfg} {k : Nat} {wds : List Nat}
    (h : deliverAt sys mask c k wds = some (.ok c')) :
    ∃ e c1 e1 wr, c.pending[k]? = some e ∧ (∀ x ∈ c.pending, e.time ≤ x.time) ∧ c.Frame c1 ∧
      e1 = { e with routes := e1.routes } ∧
      ((c' = c1.pop k e1 ∨
       (∃ i b cp, later e1 i b = .ok cp ∧ c' = (c1.pop k e1).enq cp) ∨
       ∃ ws ms bs c2, phase2 sys (c1.popP (sys.active mask) sys.sig.machines k e1) e1 ws c1.machines = .ok (ms, bs) ∧
         fill { (c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs with
                world := (settleOut sys ((c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs).time ((c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs).machines (inMachineOrder sys.sig.machines bs)
                  ((c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs).world).1 }
           (settleOut sys ((c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs).time ((c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs).machines (inMachineOrder sys.sig.machines bs)
             ((c1.popP (sys.active mask) sys.sig.machines k e1).commit sys.sig.machines ms bs).world).2 wr = .ok c2 ∧
         (c' = c2 ∨ ∃ i b cp, later e1 i b = .ok cp ∧ c' = c2.enq cp)) ∨
       fill { c.popW e with world := (worldStep sys (c.popW e) e).1 } (worldStep sys (c.popW e) e).2 wds = .ok c') := by
  rw [deliverAt_eq] at h; unfold deliverWith at h
  split at h
  · cases h
  · rename_i e he
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      split at h
      · split at h
        · cases h
        · split at h <;> cases h
        · rename_i c1 e1 wr hro
          split at h
          rotate_left
          · cases h
          obtain ⟨hfr, he1⟩ := routeOf_frame hro
          refine ⟨e, c1, e1, wds.drop (sys.nR c e), he, hc.1, hfr, he1, ?_⟩
          unfold deliverEvent at h
          simp only [] at h
          refine Or.inl ?_
          split at h
          · split at h
            · cases h; exact Or.inl rfl
            · cases h
          · split at h
            · split at h
              · simp only [Option.some.injEq] at h
                split at h
                · cases h
                · rename_i cp hcp; cases h; exact Or.inr (Or.inl ⟨_, _, cp, hcp, rfl⟩)
              · cases h
            · split at h
              · split at h <;> cases h
              · rename_i ws _
                split at h
                · split at h <;> cases h
                · rename_i ms bs hp
                  unfold settleFill at h
                  split at h
                  · simp only [Option.map_some, Option.some.injEq] at h
                    unfold duplicate at h
                    split at h
                    · cases h
                    · rename_i c2 hfill
                      refine Or.inr (Or.inr ⟨ws, ms, bs, c2, hp, hfill, ?_⟩)
                      split at h
                      · cases h; exact Or.inl rfl
                      · split at h
                        · cases h
                        · rename_i cp hcp; cases h; exact Or.inr ⟨_, _, cp, hcp, rfl⟩
                  · cases h
      · refine ⟨e, c, e, wds, he, hc.1, Cfg.Frame.refl c, rfl, Or.inr ?_⟩
        unfold worldFill at h
        split at h
        · simp only [Option.some.injEq] at h
          cases h' : fill { c.popW e with world := (worldStep sys (c.popW e) e).1 } (worldStep sys (c.popW e) e).2 wds with
          | error err => rw [h'] at h; cases h
          | ok c2 => rw [h'] at h; cases h; rfl
        · cases h
    · cases h

/-- An error of route decision: an entry without the field a route is keyed by, or a keyed
behaviour that has all its instances. -/
def Err.IsRoute (err : Err) : Prop := ∃ i, err = .routeField i ∨ err = .routeFull i

theorem routeDet_err {i : Nat} {r : Route} {e : Entry} {w : World} {st : RSt'} {er : Err}
    (h : routeDet i r e w st = .error er) : er.IsRoute := by
  unfold routeDet at h
  dsimp only at h
  cases hb : r.by_ with
  | keyed f =>
    rw [hb] at h; dsimp only at h
    cases hv : lookupField f e.payload with
    | none => rw [hv] at h; cases h; exact ⟨i, Or.inl rfl⟩
    | some v =>
      rw [hv] at h; dsimp only at h
      cases hq : List.find? (fun m => (st.1[m]?.bind fun x => x.key) == some v) (instsOf st.1 r.group) with
      | some m => rw [hq] at h; cases h
      | none =>
        rw [hq] at h; dsimp only at h
        -- `split`: a match written here would be a new matcher, not the one of `routeDet`.
        split at h
        · cases h; exact ⟨i, Or.inr rfl⟩
        · cases h
  | key f hh =>
    rw [hb] at h; dsimp only at h
    cases hv : lookupField f e.payload with
    | none => rw [hv] at h; cases h; exact ⟨i, Or.inl rfl⟩
    | some v => rw [hv] at h; cases h
  | roundRobin => rw [hb] at h; dsimp only at h; split at h <;> cases h
  | leastBusy res => rw [hb] at h; cases h
  | random => rw [hb] at h; cases h

theorem routesFrom_err {e : Entry} {w : World} : ∀ {rs : List (Nat × Route)} {st : RSt'}
    {acc : List (List Nat × Nat)} {ds : List Nat} {x : Err × List Nat},
    routesFrom e w rs st acc ds = some (.error x) → x.1.IsRoute
  | [], st, acc, ds, x, h => by simp [routesFrom] at h
  | (i, r) :: rest, st, acc, ds, x, h => by
    simp only [routesFrom] at h
    split at h
    · cases h
    · rename_i err h1
      simp only [Option.some.injEq, Except.error.injEq] at h
      subst h
      unfold routeOne at h1
      split at h1
      · split at h1
        · split at h1 <;> cases h1
        · cases h1
      · cases hd : routeDet i r e w st with
        | ok y => rw [hd] at h1; cases h1
        | error er =>
          rw [hd] at h1
          simp only [Except.map, Option.some.injEq, Except.error.injEq] at h1
          subst h1
          exact routeDet_err hd
    · exact routesFrom_err h

theorem routeOf_err {sys : Sys} {c : Cfg} {e : Entry} {ds : List Nat} {x : Err × List Nat}
    (h : routeOf sys c e ds = some (.error x)) : x.1.IsRoute := by
  unfold routeOf at h
  split at h
  · split at h
    · cases h
    · rename_i y hy; simp only [Option.some.injEq, Except.error.injEq] at h; subst h; exact routesFrom_err hy
    · cases h
  · cases h

/-- **Where a failing delivery's error comes from**: an error of the world (a time or service time
at or beyond `2^53`, a release of more units than held), a route decision, phase 1 or phase 2 (after
the route decision, which changes only liveness, keys and counters). -/
theorem deliver_error_form {sys : Sys} {mask : List Bool} {c : Cfg} {k : Nat} {wds : List Nat} {err : Err}
    (h : deliverAt sys mask c k wds = some (.error err)) :
    ∃ e, c.pending[k]? = some e ∧ (∀ x ∈ c.pending, e.time ≤ x.time) ∧
      (err.IsWorld ∨ err.IsRoute ∨ ∃ c1 e1, c.Frame c1 ∧ e1 = { e with routes := e1.routes } ∧
       ((∃ act, winners sys act (c1.popP (sys.active mask) sys.sig.machines k e1) e1 = .error err) ∨
        ∃ ws, phase2 sys (c1.popP (sys.active mask) sys.sig.machines k e1) e1 ws c1.machines = .error err)) := by
  rw [deliverAt_eq] at h; unfold deliverWith at h
  split at h
  · cases h
  · rename_i e he
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      refine ⟨e, he, hc.1, ?_⟩
      have later_err : ∀ {e : Entry} {i b : Nat} {er : Err}, later e i b = .error er → er.IsWorld := by
        intro e i b er hl
        unfold later at hl
        split at hl
        · cases hl; exact Or.inl rfl
        · cases hl
      split at h
      · split at h
        · cases h
        · rename_i x rest hro
          split at h
          · simp only [Option.some.injEq, Except.error.injEq] at h
            subst h
            exact Or.inr (Or.inl (routeOf_err hro))
          · cases h
        · rename_i c1 e1 wr hro
          split at h
          rotate_left
          · cases h
          obtain ⟨hfr, he1⟩ := routeOf_frame hro
          unfold deliverEvent at h
          simp only [] at h
          split at h
          · split at h <;> cases h
          · split at h
            · split at h
              · simp only [Option.some.injEq] at h
                split at h
                · rename_i er hl; cases h; exact Or.inl (later_err hl)
                · cases h
              · cases h
            · split at h
              · rename_i er hw
                split at h
                · cases h; exact Or.inr (Or.inr ⟨c1, e1, hfr, he1, Or.inl ⟨_, hw⟩⟩)
                · cases h
              · rename_i ws _
                split at h
                · rename_i er hr
                  split at h
                  · cases h; exact Or.inr (Or.inr ⟨c1, e1, hfr, he1, Or.inr ⟨ws, hr⟩⟩)
                  · cases h
                · rename_i ms bs hp
                  unfold settleFill at h
                  split at h
                  · simp only [Option.map_some, Option.some.injEq] at h
                    unfold duplicate at h
                    split at h
                    · rename_i er hfill
                      cases h
                      exact Or.inl (fill_err hfill (fun a ha => Or.inl (settleOut_ok _ _ _ _ _ (phase2_out_times hp _) a ha)))
                    · split at h
                      · cases h
                      · split at h
                        · rename_i er hl; cases h; exact Or.inl (later_err hl)
                        · cases h
                  · cases h
      · unfold worldFill at h
        split at h
        · simp only [Option.some.injEq] at h
          exact Or.inl (fill_err h (worldStep_ok _ _ _))
        · cases h
    · cases h

end Exegra.Core.Behav
