import Exegra.Core.Behav.SettleFacts

/-! Times stay below `2^53` and after the current time, and the queue stays sorted. -/

namespace Exegra.Core.Behav

/-! ### Times: below `2^53`, and no pending entry before the current time -/

/-- The times of a configuration are in order and bounded: the current time is below `2^53` and
no later than any pending entry's, and every pending entry's time is below `2^53`. -/
def Cfg.TimeOK (c : Cfg) : Prop :=
  c.time < timeLimit ∧ ∀ x ∈ c.pending, c.time ≤ x.time ∧ x.time < timeLimit

theorem mem_insertByTime {q : List Entry} {y x : Entry} : x ∈ insertByTime q y ↔ x = y ∨ x ∈ q := by
  rw [(insertByTime_perm q y).mem_iff]; simp

theorem mem_foldl_insertByTime {x : Entry} : (l q : List Entry) →
    x ∈ l.foldl insertByTime q → x ∈ q ∨ x ∈ l
  | [], q, h => Or.inl h
  | y :: ys, q, h => by
    rcases mem_foldl_insertByTime ys _ h with h | h
    · rcases mem_insertByTime.mp h with rfl | h
      · exact Or.inr List.mem_cons_self
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem later_ok {e cp : Entry} {i b : Nat} (h : later e i b = .ok cp) :
    e.time ≤ cp.time ∧ cp.time < timeLimit := by
  unfold later at h
  split at h
  · cases h
  · rename_i hl; cases h; exact ⟨Nat.le_add_right _ _, Nat.lt_of_not_le hl⟩


/-- What filling keeps: times in order and below `2^53`. -/
theorem crashOne_timeOK {c c' : Cfg} {fi m : Nat} {r : Option Nat} {b : Bool}
    (h : c.crashOne fi m r = .ok (c', b)) (ht : c.TimeOK) : c'.TimeOK := by
  unfold Cfg.crashOne at h
  split at h
  · split at h
    · split at h
      · cases h; exact ⟨ht.1, fun x hx => ht.2 x (List.mem_filter.mp hx).1⟩
      · split at h
        · cases h
        · rename_i hlt
          cases h
          refine ⟨ht.1, fun x hx => ?_⟩
          simp only [Cfg.enq] at hx ⊢
          rcases mem_insertByTime.mp hx with rfl | hx
          · exact ⟨Nat.le_add_right _ _, Nat.lt_of_not_le hlt⟩
          · exact ht.2 x (List.mem_filter.mp hx).1
    · cases h; exact ht
  · cases h; exact ht

theorem crashAll_timeOK {fi : Nat} {r : Option Nat} : (ms : List Nat) → {c c' : Cfg} → {any b : Bool} →
    c.crashAll fi r ms any = .ok (c', b) → c.TimeOK → c'.TimeOK
  | [], c, c', any, b, h, ht => by
    simp only [Cfg.crashAll, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ht
  | m :: ms, c, c', any, b, h, ht => by
    simp only [Cfg.crashAll] at h
    split at h
    · cases h
    · rename_i c1 b1 h1
      exact crashAll_timeOK ms h (crashOne_timeOK h1 ht)

theorem instOp_timeOK {c c' : Cfg} {o : IOp} (h : c.instOp o = .ok c') (ht : c.TimeOK) : c'.TimeOK := by
  unfold Cfg.instOp at h
  split at h
  · split at h
    · cases h
    · rename_i c1 any h1
      have h1t := crashAll_timeOK _ h1 ht
      have hti := (crashAll_core _ h1).1
      split at h
      · split at h
        · cases h
          refine ⟨h1t.1, fun x hx => ?_⟩
          simp only [Cfg.enq] at hx ⊢
          rcases mem_insertByTime.mp hx with rfl | hx
          · rw [hti]; exact ⟨Nat.le_refl _, ht.1⟩
          · exact h1t.2 x hx
        · cases h; exact h1t
      · cases h; exact h1t
  · split at h
    · split at h
      · cases h; exact ht
      · cases h; exact ht
    · cases h; exact ht

theorem fill_timeOK : {c c' : Cfg} → {acts : List Act} → {ds : List Nat} → fill c acts ds = .ok c' →
    c.TimeOK → (∀ a ∈ acts, ActOKW c.time a) → c'.TimeOK
  | c, c', [], ds, h, ht, _ => by simp only [fill, Except.ok.injEq] at h; subst h; exact ht
  | c, c', .inst o :: as, ds, h, ht, ha => by
    simp only [fill] at h
    split at h
    · cases h
    · rename_i c1 h1
      have htt := (instOp_core h1).1
      exact fill_timeOK h (instOp_timeOK h1 ht) (fun a h' => by rw [htt]; exact ha a (List.mem_cons_of_mem _ h'))
  | c, c', .ins _ _ _ e :: as, ds, h, ht, ha => by
    simp only [fill] at h
    have hae : ActOK c.time (.ins _ _ _ e) := (ha _ List.mem_cons_self).resolve_right (by simp [Act.isInst])
    refine fill_timeOK h ⟨ht.1, fun x hx => ?_⟩ (fun a h' => ha a (List.mem_cons_of_mem _ h'))
    simp only [Cfg.enq] at hx ⊢
    rcases mem_insertByTime.mp hx with rfl | hx
    · exact ⟨hae.1, hae.2 ht.1⟩
    · exact ht.2 x hx
  | c, c', .hole ri r dm waited num den :: as, ds, h, ht, ha => by
    simp only [fill] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i _ hlt
        refine fill_timeOK h ⟨ht.1, fun x hx => ?_⟩ (fun a h' => ha a (List.mem_cons_of_mem _ h'))
        simp only [Cfg.enq] at hx ⊢
        rcases mem_insertByTime.mp hx with rfl | hx
        · exact ⟨Nat.le_add_right _ _, Nat.lt_of_not_le hlt⟩
        · exact ht.2 x hx
  | c, c', .rm ri rid :: as, ds, h, ht, ha => by
    simp only [fill] at h
    exact fill_timeOK h ⟨ht.1, fun x hx => ht.2 x (List.mem_filter.mp hx).1⟩
      (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .note _ :: as, ds, h, ht, ha => by
    simp only [fill] at h
    exact fill_timeOK h ht (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .fail _ :: as, ds, h, ht, ha => by simp only [fill] at h; cases h
  | c, c', .put e :: as, ds, h, ht, ha => by
    simp only [fill] at h
    have hae : ActOK c.time (.put e) := (ha _ List.mem_cons_self).resolve_right (by simp [Act.isInst])
    refine fill_timeOK h ⟨ht.1, fun x hx => ?_⟩ (fun a h' => ha a (List.mem_cons_of_mem _ h'))
    simp only [Cfg.enq] at hx ⊢
    rcases mem_insertByTime.mp hx with rfl | hx
    · exact ⟨hae.1, hae.2 ht.1⟩
    · exact ht.2 x hx
  | c, c', .prop l k ord _ m :: as, ds, h, ht, ha => by
    simp only [fill] at h
    split at h
    · cases h
    · rename_i hlt
      have hge : c.time ≤ c.propTime l k ord (ds.headD 0) := by
        unfold Cfg.propTime; split
        · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)
        · exact Nat.le_add_right _ _
      refine fill_timeOK h ⟨ht.1, fun x hx => ?_⟩ (fun a h' => ha a (List.mem_cons_of_mem _ h'))
      simp only [Cfg.propagate, Cfg.enq] at hx ⊢
      rcases mem_insertByTime.mp hx with rfl | hx
      · exact ⟨hge, Nat.lt_of_not_le hlt⟩
      · exact ht.2 x hx

theorem mem_putAll {c : Cfg} {outs : List Entry} {x : Entry} (h : x ∈ (c.putAll outs).pending) :
    x ∈ c.pending ∨ x ∈ outs := by
  simp only [Cfg.putAll] at h
  have : ∀ (l : List Entry) (q : List Entry), x ∈ l.foldl insertByTime q → x ∈ q ∨ x ∈ l := by
    intro l
    induction l with
    | nil => intro q h; exact Or.inl h
    | cons y ys ih =>
      intro q h
      rcases ih _ h with h | h
      · rcases mem_insertByTime.mp h with rfl | h
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
  rcases this _ _ h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_filter.mp h).1

theorem pauseCopies_times {act : List (Nat × Fault)} {ms : List MState} {n : Nat} {e x : Entry}
    (hx : x ∈ pauseCopies act ms n e) (he : e.time < timeLimit) : e.time ≤ x.time ∧ x.time < timeLimit := by
  simp only [pauseCopies, List.mem_filterMap] at hx
  obtain ⟨p, -, hp⟩ := hx
  split at hp
  · split at hp
    · split at hp
      · split at hp
        · simp only [Option.some.injEq] at hp
          subst hp
          simp only []
          split
          · rename_i h; exact ⟨h.1, h.2⟩
          · exact ⟨Nat.le_refl _, he⟩
        · cases hp
      · cases hp
    · cases hp
  · cases hp

/-- A successful delivery keeps the times in order and bounded. -/
theorem deliver_timeOK {sys : Sys} {mask : List Bool} {c c' : Cfg} {k : Nat} {wds : List Nat} (ht : c.TimeOK)
    (h : deliverAt sys mask c k wds = some (.ok c')) : c'.TimeOK := by
  obtain ⟨e0, c1, e, wr, he, hmin, hfr, he1, hf⟩ := deliver_ok_form h
  have hek : e0 ∈ c.pending := List.mem_of_getElem? he
  have het : e.time = e0.time := by rw [he1]
  have hel0 : e0.time < timeLimit := (ht.2 e0 hek).2
  have hel : e.time < timeLimit := het ▸ hel0
  -- every entry left of the old queue is at `e.time` or later
  have hold : ∀ x ∈ (c1.pop k e).pending, e.time ≤ x.time ∧ x.time < timeLimit := by
    intro x hx
    have hx' : x ∈ c.pending := by
      have : x ∈ c1.pending := List.mem_of_mem_eraseIdx hx
      rwa [hfr.pending] at this
    exact ⟨het ▸ hmin x hx', (ht.2 x hx').2⟩
  have henq : ∀ (d : Cfg) (cp : Entry), d.time = e.time →
      (∀ x ∈ d.pending, e.time ≤ x.time ∧ x.time < timeLimit) →
      e.time ≤ cp.time ∧ cp.time < timeLimit → (d.enq cp).TimeOK := by
    intro d cp hd hp hcp
    refine ⟨by simp only [Cfg.enq]; rw [hd]; exact hel, fun x hx => ?_⟩
    simp only [Cfg.enq] at hx ⊢
    rw [hd]
    rcases mem_insertByTime.mp hx with rfl | hx
    · exact hcp
    · exact hp x hx
  have hcommit : ∀ ws ms bs, phase2 sys (c1.popP (sys.active mask) sys.sig.machines k e) e ws c1.machines = .ok (ms, bs) →
      ∀ x ∈ ((c1.popP (sys.active mask) sys.sig.machines k e).commit sys.sig.machines ms bs).pending,
        e.time ≤ x.time ∧ x.time < timeLimit := by
    intro ws ms bs _ x hx
    simp only [Cfg.commit] at hx
    rcases mem_putAll (List.mem_filter.mp hx).1 with hx | hx
    · exact hold x hx
    · exact pauseCopies_times hx hel
  rcases hf with (rfl | ⟨i, b, cp, hcp, rfl⟩ | ⟨ws, ms, bs, c2, hp, hfill, rfl | ⟨i, b, cp, hcp, rfl⟩⟩) | hw
  · exact ⟨hel, hold⟩
  · exact henq _ cp rfl hold (later_ok hcp)
  · exact fill_timeOK hfill ⟨hel, hcommit ws ms bs hp⟩ (fun a ha => Or.inl (settleOut_ok _ _ _ _ _ (phase2_out_times hp _) a ha))
  · have h2 := fill_timeOK hfill ⟨hel, hcommit ws ms bs hp⟩ (fun a ha => Or.inl (settleOut_ok _ _ _ _ _ (phase2_out_times hp _) a ha))
    have hf2 := fill_frameW hfill
    exact henq _ cp hf2.2.1 (fun x hx => ⟨by have := (h2.2 x hx).1; rw [hf2.2.1] at this; exact this, (h2.2 x hx).2⟩)
      (later_ok hcp)
  · have hpw : (c.popW e0).TimeOK := ⟨hel0, fun x hx => by
      have hx' : x ∈ c.pending := List.mem_of_mem_erase hx
      exact ⟨hmin x hx', (ht.2 x hx').2⟩⟩
    exact fill_timeOK hw hpw (worldStep_ok _ _ _)

/-! ### The queue stays sorted by time -/

/-- The pending entries are sorted by time. -/
def Cfg.Sorted (c : Cfg) : Prop := c.pending.Pairwise (fun a b => a.time ≤ b.time)

theorem insertByTime_sorted {q : List Entry} (hq : q.Pairwise (fun a b => a.time ≤ b.time))
    (y : Entry) : (insertByTime q y).Pairwise (fun a b => a.time ≤ b.time) := by
  induction q with
  | nil => exact List.pairwise_singleton _ _
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hq
    simp only [insertByTime]
    split
    · rename_i hlt
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hq⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_of_lt hlt
      · exact Nat.le_trans (Nat.le_of_lt hlt) (hx z hz)
    · rename_i hlt
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hxs⟩
      rcases mem_insertByTime.mp hz with rfl | hz
      · exact Nat.le_of_not_lt hlt
      · exact hx z hz

theorem foldl_insertByTime_sorted : (l : List Entry) → {q : List Entry} →
    q.Pairwise (fun a b => a.time ≤ b.time) →
    (l.foldl insertByTime q).Pairwise (fun a b => a.time ≤ b.time)
  | [], _, hq => hq
  | y :: ys, _, hq => foldl_insertByTime_sorted ys (insertByTime_sorted hq y)

/-- What filling keeps: the queue sorted by time. -/
theorem crashOne_sorted {c c' : Cfg} {fi m : Nat} {r : Option Nat} {b : Bool}
    (h : c.crashOne fi m r = .ok (c', b)) (hs : c.pending.Pairwise (fun a b => a.time ≤ b.time)) :
    c'.pending.Pairwise (fun a b => a.time ≤ b.time) := by
  unfold Cfg.crashOne at h
  split at h
  · split at h
    · split at h
      · cases h; exact hs.sublist List.filter_sublist
      · split at h
        · cases h
        · cases h; exact insertByTime_sorted (hs.sublist List.filter_sublist) _
    · cases h; exact hs
  · cases h; exact hs

theorem crashAll_sorted {fi : Nat} {r : Option Nat} : (ms : List Nat) → {c c' : Cfg} → {any b : Bool} →
    c.crashAll fi r ms any = .ok (c', b) → c.pending.Pairwise (fun a b => a.time ≤ b.time) →
    c'.pending.Pairwise (fun a b => a.time ≤ b.time)
  | [], c, c', any, b, h, hs => by
    simp only [Cfg.crashAll, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hs
  | m :: ms, c, c', any, b, h, hs => by
    simp only [Cfg.crashAll] at h
    split at h
    · cases h
    · rename_i c1 b1 h1
      exact crashAll_sorted ms h (crashOne_sorted h1 hs)

theorem instOp_sorted {c c' : Cfg} {o : IOp} (h : c.instOp o = .ok c')
    (hs : c.pending.Pairwise (fun a b => a.time ≤ b.time)) : c'.pending.Pairwise (fun a b => a.time ≤ b.time) := by
  unfold Cfg.instOp at h
  split at h
  · split at h
    · cases h
    · rename_i c1 any h1
      have h1s := crashAll_sorted _ h1 hs
      split at h
      · split at h
        · cases h; exact insertByTime_sorted h1s _
        · cases h; exact h1s
      · cases h; exact h1s
  · split at h
    · split at h
      · cases h; exact hs
      · cases h; exact hs
    · cases h; exact hs

theorem fill_sorted : {c c' : Cfg} → {acts : List Act} → {ds : List Nat} →
    fill c acts ds = .ok c' → c.pending.Pairwise (fun a b => a.time ≤ b.time) →
    c'.pending.Pairwise (fun a b => a.time ≤ b.time)
  | c, c', [], ds, h, hs => by simp only [fill, Except.ok.injEq] at h; subst h; exact hs
  | c, c', .inst o :: as, ds, h, hs => by
    simp only [fill] at h
    split at h
    · cases h
    · rename_i c1 h1
      exact fill_sorted h (instOp_sorted h1 hs)
  | c, c', .ins _ _ _ e :: as, ds, h, hs => by
    simp only [fill] at h
    exact fill_sorted h (insertByTime_sorted hs e)
  | c, c', .hole ri r dm waited num den :: as, ds, h, hs => by
    simp only [fill] at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact fill_sorted h (insertByTime_sorted hs _)
  | c, c', .rm ri rid :: as, ds, h, hs => by
    simp only [fill] at h
    exact fill_sorted h (hs.sublist List.filter_sublist)
  | c, c', .note _ :: as, ds, h, hs => by
    simp only [fill] at h
    exact fill_sorted h hs
  | c, c', .fail _ :: as, ds, h, hs => by simp only [fill] at h; cases h
  | c, c', .put e :: as, ds, h, hs => by
    simp only [fill] at h
    exact fill_sorted h (insertByTime_sorted hs e)
  | c, c', .prop l k ord _ m :: as, ds, h, hs => by
    simp only [fill] at h
    split at h
    · cases h
    · exact fill_sorted h (insertByTime_sorted hs _)

theorem putAll_sorted {c : Cfg} (hs : c.pending.Pairwise (fun a b => a.time ≤ b.time)) (outs : List Entry) :
    (c.putAll outs).pending.Pairwise (fun a b => a.time ≤ b.time) := by
  simp only [Cfg.putAll]
  generalize outs.filter Entry.isEvent = l
  induction l generalizing c with
  | nil => exact hs
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (c := c.enq x) (insertByTime_sorted hs x)

/-- A successful delivery keeps the queue sorted. -/
theorem deliver_sorted {sys : Sys} {mask : List Bool} {c c' : Cfg} {k : Nat} {wds : List Nat} (hs : c.Sorted)
    (h : deliverAt sys mask c k wds = some (.ok c')) : c'.Sorted := by
  obtain ⟨e0, c1, e, wr, _, _, hfr, _, hf⟩ := deliver_ok_form h
  have hp : (c1.pop k e).pending.Pairwise (fun a b => a.time ≤ b.time) := by
    simp only [Cfg.pop, hfr.pending]; exact hs.sublist (List.eraseIdx_sublist _ _)
  have hc : ∀ ms bs, ((c1.popP (sys.active mask) sys.sig.machines k e).commit sys.sig.machines ms bs).pending.Pairwise
      (fun a b => a.time ≤ b.time) := fun ms bs => (putAll_sorted hp _).sublist List.filter_sublist
  rcases hf with (rfl | ⟨i, b, cp, _, rfl⟩ | ⟨ws, ms, bs, c2, _, hfill, rfl | ⟨i, b, cp, _, rfl⟩⟩) | hw
  · exact hp
  · exact insertByTime_sorted hp cp
  · exact fill_sorted hfill (hc ms bs)
  · exact insertByTime_sorted (fill_sorted hfill (hc ms bs)) cp
  · exact fill_sorted hw (hs.sublist (List.erase_sublist ..))

theorem initCfg_pending (sys : Sys) (mask : List Bool) :
    (sys.initCfg mask).pending =
      (sys.active mask).foldl sys.edgeStep ((sys.active mask).foldl injectStep sys.init.pending) := rfl

theorem foldl_edgeStep_sorted (sys : Sys) : (l : List (Nat × Fault)) → {q : List Entry} →
    q.Pairwise (fun a b => a.time ≤ b.time) →
    (l.foldl sys.edgeStep q).Pairwise (fun a b => a.time ≤ b.time)
  | [], _, hq => hq
  | p :: ps, _, hq => foldl_edgeStep_sorted sys ps (by
      unfold Sys.edgeStep; split
      · split
        · exact insertByTime_sorted (insertByTime_sorted hq _) _
        · exact insertByTime_sorted hq _
        · exact hq
      · split
        · exact insertByTime_sorted hq _
        · exact hq)

theorem mem_foldl_edgeStep {sys : Sys} {x : Entry} : (l : List (Nat × Fault)) → (q : List Entry) →
    x ∈ l.foldl sys.edgeStep q → x ∈ q ∨ (∃ p ∈ l, p.2.kind.isRes = true ∧ ∃ a u, p.2.window = some (a, u) ∧
      (x.time = a ∨ u = some x.time)) ∨ ∃ p ∈ l, x.time = p.2.at_
  | [], q, h => Or.inl h
  | p :: ps, q, h => by
    rcases mem_foldl_edgeStep ps _ h with h | ⟨p', hp', hr, a, u, hw, ht⟩ | ⟨p', hp', ht⟩
    · unfold Sys.edgeStep at h
      split at h
      · rename_i hc
        have hr : p.2.kind.isRes = true := by simp only [Sys.edgeOk, Bool.and_eq_true] at hc; exact hc.1
        split at h
        · rename_i a u hw
          rcases mem_insertByTime.mp h with rfl | h
          · exact Or.inr (Or.inl ⟨p, List.mem_cons_self, hr, a, some u, hw, Or.inr rfl⟩)
          · rcases mem_insertByTime.mp h with rfl | h
            · exact Or.inr (Or.inl ⟨p, List.mem_cons_self, hr, a, some u, hw, Or.inl rfl⟩)
            · exact Or.inl h
        · rename_i a hw
          rcases mem_insertByTime.mp h with rfl | h
          · exact Or.inr (Or.inl ⟨p, List.mem_cons_self, hr, a, none, hw, Or.inl rfl⟩)
          · exact Or.inl h
        · exact Or.inl h
      · split at h
        · rcases mem_insertByTime.mp h with rfl | h
          · exact Or.inr (Or.inr ⟨p, List.mem_cons_self, rfl⟩)
          · exact Or.inl h
        · exact Or.inl h
    · exact Or.inr (Or.inl ⟨p', List.mem_cons_of_mem _ hp', hr, a, u, hw, ht⟩)
    · exact Or.inr (Or.inr ⟨p', List.mem_cons_of_mem _ hp', ht⟩)

theorem foldl_injectStep_sorted : (l : List (Nat × Fault)) → {q : List Entry} →
    q.Pairwise (fun a b => a.time ≤ b.time) →
    (l.foldl injectStep q).Pairwise (fun a b => a.time ≤ b.time)
  | [], _, hq => hq
  | p :: ps, _, hq => foldl_injectStep_sorted ps (by
      unfold injectStep; split
      · exact insertByTime_sorted hq _
      · exact hq)

theorem mem_foldl_injectStep {x : Entry} : (l : List (Nat × Fault)) → (q : List Entry) →
    x ∈ l.foldl injectStep q → x ∈ q ∨ ∃ p ∈ l, x.time = p.2.at_
  | [], q, h => Or.inl h
  | p :: ps, q, h => by
    rcases mem_foldl_injectStep ps _ h with h | ⟨p', hp', ht⟩
    · unfold injectStep at h
      split at h
      · rcases mem_insertByTime.mp h with rfl | h
        · exact Or.inr ⟨p, List.mem_cons_self, rfl⟩
        · exact Or.inl h
      · exact Or.inl h
    · exact Or.inr ⟨p', List.mem_cons_of_mem _ hp', ht⟩

/-- Inserting the injected entries keeps a sorted queue sorted. -/
theorem initCfg_sorted (sys : Sys) (mask : List Bool) (h : sys.init.Sorted) :
    (sys.initCfg mask).Sorted := by
  simp only [Cfg.Sorted, initCfg_pending]
  exact foldl_edgeStep_sorted sys _ (foldl_injectStep_sorted _ h)

/-- **The queue is sorted in every reachable state** when it is sorted initially. -/
theorem sorted_invariant_of_init (sys : Sys) (h : sys.init.Sorted) :
    (Sys.lts sys).Invariant (fun s => s.cfg.Sorted) := by
  refine LTS.safe_of_inductive (I := fun s => s.cfg.Sorted) ⟨?_, ?_⟩ (fun _ h => h)
  · intro s hs
    obtain ⟨mask, _, rfl⟩ := hs
    exact initCfg_sorted sys mask h
  · intro s l t hs hst
    cases s with
    | err m c => exact absurd hst id
    | run m c =>
      obtain ⟨k, hst'⟩ := step_deliverAt (show Step sys m c l t from hst)
      cases hd : deliverAt (sys.resolve l.draws) m c k l.wdraws with
      | none => rw [hd] at hst'; cases hst'
      | some r =>
        rw [hd] at hst'
        cases r with
        | error err => cases hst'; exact hs
        | ok c' => cases hst'; exact deliver_sorted hs hd

/-- The initial time is 0, and every initial pending entry, injected entry and fault edge is below
`2^53`. -/
def Sys.TimesOK (sys : Sys) : Prop :=
  sys.init.time = 0 ∧ (∀ x ∈ sys.init.pending, x.time < timeLimit) ∧
    ∀ f ∈ sys.faults, f.at_ < timeLimit ∧ f.edgesBelow = true

theorem initCfg_timeOK (sys : Sys) (mask : List Bool) (h : sys.TimesOK) : (sys.initCfg mask).TimeOK := by
  obtain ⟨h0, hp, hf⟩ := h
  refine ⟨by simp only [Sys.initCfg]; rw [h0]; decide, fun x hx => ?_⟩
  rw [initCfg_pending] at hx
  simp only [Sys.initCfg]
  rw [h0]
  refine ⟨Nat.zero_le _, ?_⟩
  rcases mem_foldl_edgeStep _ _ hx with hx | ⟨p, hpm, hr, a, u, hw, ht⟩ | ⟨p, hpm, ht⟩
  · rcases mem_foldl_injectStep _ _ hx with hx | ⟨p, hpm, ht⟩
    · exact hp x hx
    · rw [ht]
      have hmem : p.2 ∈ sys.faults := (List.of_mem_zip (List.mem_filter.mp hpm).1).2
      exact (hf _ hmem).1
  · have hmem : p.2 ∈ sys.faults := (List.of_mem_zip (List.mem_filter.mp hpm).1).2
    have he := (hf _ hmem).2
    simp only [Fault.edgesBelow, hr, hw, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq, Option.all_eq_true] at he
    rcases ht with ht | ht
    · rw [ht]; exact he.1
    · subst ht; exact he.2 _ rfl
  · rw [ht]
    have hmem : p.2 ∈ sys.faults := (List.of_mem_zip (List.mem_filter.mp hpm).1).2
    exact (hf _ hmem).1

/-- **Times stay in order and below `2^53`** in every reachable state. -/
theorem time_invariant (sys : Sys) (h : sys.TimesOK) :
    (Sys.lts sys).Invariant (fun s => s.cfg.TimeOK) := by
  refine LTS.safe_of_inductive (I := fun s => s.cfg.TimeOK) ⟨?_, ?_⟩ (fun _ h => h)
  · intro s hs
    obtain ⟨mask, _, rfl⟩ := hs
    exact initCfg_timeOK sys mask h
  · intro s l t hs hst
    cases s with
    | err m c => exact absurd hst id
    | run m c =>
      obtain ⟨k, hst'⟩ := step_deliverAt (show Step sys m c l t from hst)
      cases hd : deliverAt (sys.resolve l.draws) m c k l.wdraws with
      | none => rw [hd] at hst'; cases hst'
      | some r =>
        rw [hd] at hst'
        cases r with
        | error err => cases hst'; exact hs
        | ok c' => cases hst'; exact deliver_timeOK hs hd

end Exegra.Core.Behav
