import Exegra.Core.Behav.Facts

/-! The pending list is a multiset: bisimulation up to permutation. -/

namespace Exegra.Core.Behav

/-! ### The pending list is a multiset: bisimulation up to permutation -/

/-- Configurations equal up to a permutation of the pending list. -/
def Cfg.Approx (c c' : Cfg) : Prop :=
  c.time = c'.time ∧ c.machines = c'.machines ∧
    (c.attempts = c'.attempts ∧ c.attCap = c'.attCap ∧ c.world = c'.world ∧ c.counters = c'.counters) ∧
    c.pending.Perm c'.pending

/-- States equal up to a permutation of the pending list. -/
def State.Approx : State → State → Prop
  | .run m c, .run m' c' => m = m' ∧ c.Approx c'
  | .err m c, .err m' c' => m = m' ∧ c.Approx c'
  | _, _ => False

theorem Cfg.Approx.refl (c : Cfg) : c.Approx c := ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, List.Perm.refl _⟩

theorem foldl_insertByTime_perm (l : List Entry) :
    ∀ p q : List Entry, p.Perm q → (l.foldl insertByTime p).Perm (l.foldl insertByTime q) := by
  induction l with
  | nil => intro p q h; exact h
  | cons x xs ih =>
    intro p q h
    exact ih _ _ ((insertByTime_perm p x).trans ((h.cons x).trans (insertByTime_perm q x).symm))

theorem Cfg.enq_approx {c c' : Cfg} (h : c.Approx c') (x : Entry) : (c.enq x).Approx (c'.enq x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, (insertByTime_perm _ _).trans ((h4.cons x).trans (insertByTime_perm _ _).symm)⟩

theorem Cfg.commit_approx {c c' : Cfg} (h : c.Approx c') (n : Nat) (ms : List MState) (bs : Emitted) :
    (c.commit n ms bs).Approx (c'.commit n ms bs) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, rfl, h3, h4.filter _⟩

theorem Cfg.popE_approx {c c' : Cfg} (h : c.Approx c') (e : Entry) : (c.popE e).Approx (c'.popE e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨rfl, h2, ⟨show c.bumpAttempts e.event = c'.bumpAttempts e.event by
    unfold Cfg.bumpAttempts Cfg.attemptsOf; rw [h3.1, h3.2.1], h3.2.1, h3.2.2.1, h3.2.2.2⟩, h4.erase e⟩

theorem Cfg.putAll_approx {c c' : Cfg} (h : c.Approx c') (outs : List Entry) :
    (c.putAll outs).Approx (c'.putAll outs) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, foldl_insertByTime_perm _ _ _ h4⟩

theorem Cfg.popEP_approx {c c' : Cfg} (h : c.Approx c') (act : List (Nat × Fault)) (n : Nat) (e e1 : Entry) :
    (c.popEP act n e e1).Approx (c'.popEP act n e e1) := by
  unfold Cfg.popEP
  rw [h.2.1]
  exact Cfg.putAll_approx (Cfg.popE_approx h e) _

theorem ctxOf_congr {c1 c2 : Cfg} (e : Entry) (own : MState) (h1 : c1.machines = c2.machines)
    (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) : ctxOf c1 e own = ctxOf c2 e own := by
  simp only [ctxOf, h1, h2, h3]

theorem runEffects_congr {S : Sig} {me : Fin S.machines} {c1 c2 : Cfg} (e : Entry)
    (h1 : c1.machines = c2.machines) (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) :
    ∀ (effs : List (Effect S me)) (own : MState), runEffects c1 e effs own = runEffects c2 e effs own
  | [], own => by simp only [runEffects]
  | .set v rhs :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest]
  | .emit ev after pl :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest, h2]
  | .timer n after ev pl :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest, h2]
  | .cancel n :: rest, own => by
    simp only [runEffects, runEffects_congr e h1 h2 h3 rest]
  | .reply ev after pl :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest, h2]
  | .request res cls units ux kind thenEv refused demand site pl :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest, opEntry, h2]
  | .release res cls units ux :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest, opEntry, h2]
  | .send ev l fan rep size chk pl :: rest, own => by
    simp only [runEffects, ctxOf_congr e own h1 h2 h3, runEffects_congr e h1 h2 h3 rest, sendEntry, h2]

theorem fireOne_congr {sys : Sys} {c1 c2 : Cfg} (e : Entry) (w : Winner sys) (own : MState)
    (h1 : c1.machines = c2.machines) (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) :
    fireOne sys c1 e w own = fireOne sys c2 e w own := by
  simp only [fireOne, runEffects_congr e h1 h2 h3]

theorem phase2_congr {sys : Sys} {c1 c2 : Cfg} (e : Entry) (h1 : c1.machines = c2.machines)
    (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) :
    ∀ (ws : List (Winner sys)) (ms : List MState), phase2 sys c1 e ws ms = phase2 sys c2 e ws ms
  | [], ms => by simp only [phase2]
  | w :: ws, ms => by
    simp only [phase2, fireOne_congr e w _ h1 h2 h3]
    cases ms[w.mach.val]? with
    | none => rfl
    | some own =>
      simp only []
      cases fireOne sys c2 e w own with
      | error err => rfl
      | ok r => simp only [phase2_congr e h1 h2 h3 ws]

theorem scan_congr {sys : Sys} {act : List (Nat × Fault)} {c1 c2 : Cfg} (e : Entry)
    (m : Fin sys.sig.machines) (own : MState) (h1 : c1.machines = c2.machines)
    (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) :
    ∀ is : List (Fin (sys.trans m).length), scan sys act c1 e m own is = scan sys act c2 e m own is
  | [] => by simp only [scan]
  | i :: is => by
    simp only [scan, ctxOf_congr e own h1 h2 h3, scan_congr e m own h1 h2 h3 is]

theorem winnersOf_congr {sys : Sys} {act : List (Nat × Fault)} {c1 c2 : Cfg} (e : Entry)
    (h1 : c1.machines = c2.machines) (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) :
    ∀ ms : List (Fin sys.sig.machines), winnersOf sys act c1 e ms = winnersOf sys act c2 e ms
  | [] => by simp only [winnersOf]
  | m :: ms => by
    simp only [winnersOf, choose, h1, scan_congr e m _ h1 h2 h3, winnersOf_congr e h1 h2 h3 ms]

theorem winners_congr {sys : Sys} {act : List (Nat × Fault)} {c1 c2 : Cfg} (e : Entry)
    (h1 : c1.machines = c2.machines) (h2 : c1.time = c2.time) (h3 : c1.world = c2.world) :
    winners sys act c1 e = winners sys act c2 e := by
  simp only [winners_eq, winnersOf_congr e h1 h2 h3, h1]

theorem Cfg.Approx.symm {c c' : Cfg} (h : c.Approx c') : c'.Approx c :=
  ⟨h.1.symm, h.2.1.symm, ⟨h.2.2.1.1.symm, h.2.2.1.2.1.symm, h.2.2.1.2.2.1.symm, h.2.2.1.2.2.2.symm⟩,
    h.2.2.2.symm⟩

theorem Dup.approx {act : List (Nat × Fault)} {e : Entry} {att : Nat} {c1 c1' c2 : Cfg}
    (h : c1.Approx c1') (hd : Dup act e att c1 c2) : ∃ c2', Dup act e att c1' c2' ∧ c2.Approx c2' := by
  cases hd with
  | none h0 => exact ⟨c1', Dup.none h0, h⟩
  | some h0 hl => exact ⟨c1'.enq _, Dup.some h0 hl, Cfg.enq_approx h _⟩

theorem Cfg.withWorld_approx {c c' : Cfg} (h : c.Approx c') (w : World) :
    ({ c with world := w } : Cfg).Approx { c' with world := w } :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, rfl, h.2.2.1.2.2.2⟩, h.2.2.2⟩

theorem Cfg.popW_approx {c c' : Cfg} (h : c.Approx c') (e : Entry) : (c.popW e).Approx (c'.popW e) :=
  ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.erase e⟩

/-- Filling configurations equal up to a permutation of the pending list gives such
configurations, or the same error. -/
theorem crashOne_approx {c c' : Cfg} (h : c.Approx c') (fi m : Nat) (r : Option Nat) :
    (∀ c2 b, c.crashOne fi m r = .ok (c2, b) → ∃ c2', c'.crashOne fi m r = .ok (c2', b) ∧ c2.Approx c2') ∧
    (∀ err, c.crashOne fi m r = .error err → c'.crashOne fi m r = .error err) := by
  obtain ⟨ht, hm, hr, hp⟩ := h
  unfold Cfg.crashOne
  rw [hm, ht]
  cases c'.machines[m]? with
  | none =>
    refine ⟨fun c2 b hc => ?_, fun err he => by cases he⟩
    cases hc; exact ⟨_, rfl, ⟨ht, hm, hr, hp⟩⟩
  | some x =>
    simp only []
    by_cases hu : (x.live && x.up) = true
    · rw [if_pos hu, if_pos hu]
      cases r with
      | none =>
        refine ⟨fun c2 b hc => ?_, fun err he => by cases he⟩
        cases hc
        refine ⟨_, rfl, ?_⟩
        exact ⟨rfl, rfl, hr, hp.filter _⟩
      | some d =>
        simp only []
        by_cases hl : timeLimit ≤ c'.time + d
        · rw [if_pos hl, if_pos hl]
          exact ⟨fun c2 b hc => (by cases hc), fun err he => he⟩
        · rw [if_neg hl, if_neg hl]
          refine ⟨fun c2 b hc => ?_, fun err he => by cases he⟩
          cases hc
          refine ⟨_, rfl, Cfg.enq_approx ?_ _⟩
          exact ⟨rfl, rfl, hr, hp.filter _⟩
    · rw [if_neg hu, if_neg hu]
      refine ⟨fun c2 b hc => ?_, fun err he => by cases he⟩
      cases hc; exact ⟨_, rfl, ⟨ht, hm, hr, hp⟩⟩

theorem crashAll_approx {fi : Nat} {r : Option Nat} : (ms : List Nat) → {c c' : Cfg} → c.Approx c' → (any : Bool) →
    (∀ c2 b, c.crashAll fi r ms any = .ok (c2, b) → ∃ c2', c'.crashAll fi r ms any = .ok (c2', b) ∧ c2.Approx c2') ∧
    (∀ err, c.crashAll fi r ms any = .error err → c'.crashAll fi r ms any = .error err)
  | [], c, c', h, any => by
    refine ⟨fun c2 b hc => ?_, fun err he => ?_⟩
    · simp only [Cfg.crashAll, Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨c', rfl, h⟩
    · simp [Cfg.crashAll] at he
  | m :: ms, c, c', h, any => by
    obtain ⟨h1, h2⟩ := crashOne_approx h fi m r
    simp only [Cfg.crashAll]
    refine ⟨fun c2 b hc => ?_, fun err he => ?_⟩
    · split at hc
      · cases hc
      · rename_i c3 b3 h3
        obtain ⟨c3', h3', hA⟩ := h1 c3 b3 h3
        rw [h3']
        exact (crashAll_approx ms hA (any || b3)).1 c2 b hc
    · split at he
      · rename_i e3 h3; cases he; rw [h2 _ h3]
      · rename_i c3 b3 h3
        obtain ⟨c3', h3', hA⟩ := h1 c3 b3 h3
        rw [h3']
        exact (crashAll_approx ms hA (any || b3)).2 err he

theorem instOp_approx {c c' : Cfg} (h : c.Approx c') (o : IOp) :
    (∀ c2, c.instOp o = .ok c2 → ∃ c2', c'.instOp o = .ok c2' ∧ c2.Approx c2') ∧
    (∀ err, c.instOp o = .error err → c'.instOp o = .error err) := by
  cases o with
  | crash fi ms r n =>
    obtain ⟨h1, h2⟩ := crashAll_approx (fi := fi) (r := r) ms h false
    have ht := h.1
    simp only [Cfg.instOp]
    refine ⟨fun c2 hc => ?_, fun err he => ?_⟩
    · cases hcr : c.crashAll fi r ms false with
      | error e3 => simp only [hcr] at hc; cases hc
      | ok p =>
        obtain ⟨c3, b3⟩ := p
        simp only [hcr] at hc
        obtain ⟨c3', h3', hA⟩ := h1 c3 b3 hcr
        simp only [h3', ← ht]
        cases n with
        | none => cases hc; exact ⟨_, rfl, hA⟩
        | some q =>
          obtain ⟨ev, pl⟩ := q
          cases b3 with
          | true => cases hc; exact ⟨_, rfl, Cfg.enq_approx hA _⟩
          | false => cases hc; exact ⟨_, rfl, hA⟩
    · cases hcr : c.crashAll fi r ms false with
      | error e3 => simp only [hcr] at he; cases he; simp only [h2 _ hcr]
      | ok p =>
        obtain ⟨c3, b3⟩ := p
        simp only [hcr] at he
        cases n with
        | none => cases he
        | some q => obtain ⟨ev, pl⟩ := q; cases b3 <;> cases he
  | restart m k x =>
    obtain ⟨ht, hm, hr, hp⟩ := h
    simp only [Cfg.instOp]
    rw [hm]
    cases c'.machines[m]? with
    | none =>
      refine ⟨fun c2 hc => ?_, fun err he => by cases he⟩
      cases hc; exact ⟨_, rfl, ⟨ht, hm, hr, hp⟩⟩
    | some y =>
      simp only []
      by_cases hu : (!y.up && y.inc == k) = true
      · simp only [hu, ↓reduceIte]
        refine ⟨fun c2 hc => ?_, fun err he => by cases he⟩
        cases hc; exact ⟨_, rfl, ⟨ht, rfl, hr, hp⟩⟩
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun c2 hc => ?_, fun err he => by cases he⟩
        cases hc; exact ⟨_, rfl, ⟨ht, hm, hr, hp⟩⟩

theorem fill_approx : {c c' : Cfg} → c.Approx c' → (acts : List Act) → (ds : List Nat) →
    (∀ c2, fill c acts ds = .ok c2 → ∃ c2', fill c' acts ds = .ok c2' ∧ c2.Approx c2') ∧
    (∀ err, fill c acts ds = .error err → fill c' acts ds = .error err)
  | c, c', hA, [], ds => by
    refine ⟨fun c2 h => ?_, fun err h => ?_⟩
    · simp only [fill, Except.ok.injEq] at h; subst h; exact ⟨c', rfl, hA⟩
    · simp [fill] at h
  | c, c', h, .inst o :: as, ds => by
    simp only [fill]
    obtain ⟨h1, h2⟩ := instOp_approx h o
    refine ⟨fun c2 hc => ?_, fun err he => ?_⟩
    · split at hc
      · cases hc
      · rename_i c3 h3
        obtain ⟨c3', h3', hA⟩ := h1 c3 h3
        rw [h3']
        exact (fill_approx hA as ds).1 c2 hc
    · split at he
      · rename_i e3 h3; cases he; rw [h2 _ h3]
      · rename_i c3 h3
        obtain ⟨c3', h3', hA⟩ := h1 c3 h3
        rw [h3']
        exact (fill_approx hA as ds).2 err he
  | c, c', h, .ins _ _ _ e :: as, ds => by
    simp only [fill]
    exact fill_approx (Cfg.enq_approx h e) as ds
  | c, c', h, .hole ri r dm waited num den :: as, ds => by
    simp only [fill]
    rw [h.1]
    split
    · exact ⟨fun _ h => (by cases h), fun _ h => h⟩
    · split
      · exact ⟨fun _ h => (by cases h), fun _ h => h⟩
      · exact fill_approx (Cfg.enq_approx h _) as ds.tail
  | c, c', h, .rm ri rid :: as, ds => by
    simp only [fill]
    have hA : ({ c with pending := c.pending.filter (fun x => x.kind != .waitTimeout ri rid) } : Cfg).Approx
        { c' with pending := c'.pending.filter (fun x => x.kind != .waitTimeout ri rid) } :=
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.filter _⟩
    exact fill_approx hA as ds
  | c, c', h, .note _ :: as, ds => by
    simp only [fill]
    exact fill_approx h as ds
  | c, c', h, .fail _ :: as, ds => by
    simp only [fill]
    exact ⟨fun _ h => (by cases h), fun _ h => h⟩
  | c, c', h, .put e :: as, ds => by
    simp only [fill]
    exact fill_approx (Cfg.enq_approx h e) as ds
  | c, c', h, .prop l k ord _ m :: as, ds => by
    simp only [fill]
    have ht : c.propTime l k ord (ds.headD 0) = c'.propTime l k ord (ds.headD 0) := by
      unfold Cfg.propTime; rw [h.1, h.2.2.1.2.2.1]
    rw [ht]
    split
    · exact ⟨fun _ h => (by cases h), fun _ h => h⟩
    · have hA : (c.propagate l k ord (c'.propTime l k ord (ds.headD 0)) m).Approx
          (c'.propagate l k ord (c'.propTime l k ord (ds.headD 0)) m) := by
        have he := Cfg.enq_approx h (propEntry (c'.propTime l k ord (ds.headD 0)) m)
        unfold Cfg.propagate
        rw [h.2.2.1.2.2.1]
        exact Cfg.withWorld_approx he _
      exact fill_approx hA as ds.tail

theorem worldStep_congr {sys : Sys} {c1 c2 : Cfg} (e : Entry) (h1 : c1.time = c2.time)
    (h2 : c1.world = c2.world) : worldStep sys c1 e = worldStep sys c2 e := by
  unfold worldStep worldStepR
  rw [h1, h2]

/-- **The pending list is a multiset**: configurations that differ only by a permutation of the
pending list have the same steps, with the same labels, up to a permutation of the pending list of
the successors (the label names the entry, not its position). -/
theorem pending_perm_bisim {sys : Sys} {m : List Bool} {c c' : Cfg} {l : Label} {t : State}
    (hp : c.pending.Perm c'.pending) (ht : c.time = c'.time) (hm : c.machines = c'.machines)
    (ha : c.attempts = c'.attempts ∧ c.attCap = c'.attCap ∧ c.world = c'.world ∧ c.counters = c'.counters)
    (h : Step sys m c l t) :
    ∃ t', Step sys m c' l t' ∧ t'.Approx t := by
  have hca : c.Approx c' := ⟨ht, hm, ha, hp⟩
  have hca' : c'.Approx c := hca.symm
  have hrdy : ∀ {e}, Ready sys c e → Ready sys c' e := by
    intro e ⟨h1, h2, h3⟩
    exact ⟨hp.mem_iff.mp h1, fun x hx => h2 x (hp.mem_iff.mpr hx), h3⟩
  -- a route decision from `c` is one from `c'`, up to the permutation
  have hnR : sys.nR c' l.entry = sys.nR c l.entry := by
    simp only [Sys.nR]; rw [routeHoles_congr hm ha.2.2.2 ha.2.2.1]
  have hroute : ∀ {c1 e1 wr}, routeOf sys c l.entry (l.wdraws.take (sys.nR c l.entry)) = some (.ok (c1, e1, wr)) →
      ∃ c1', routeOf sys c' l.entry (l.wdraws.take (sys.nR c' l.entry)) = some (.ok (c1', e1, wr)) ∧
        c1.Approx c1' := by
    intro c1 e1 wr h
    rw [hnR]
    obtain ⟨c1', h', e', -⟩ :=
      (routeOf_congr (sys := sys) l.entry _ hm ha.2.2.2 ha.2.2.1).2.2 _ _ _ h
    refine ⟨c1', h', ?_⟩
    subst e'
    have hf := (routeOf_frame h).1
    exact ⟨hf.time.trans ht, rfl, ⟨hf.attempts.trans ha.1, hf.attCap.trans ha.2.1, hf.world.trans ha.2.2.1, rfl⟩,
      by rw [hf.pending]; exact hp⟩
  -- facts about configurations equal up to the permutation
  have gen : ∀ {d d' : Cfg}, d.Approx d' → ∀ e : Entry,
      d'.attemptsOf e.event = d.attemptsOf e.event ∧
      (∀ A n act s, winners s act (d'.popEP A n l.entry e) e = winners s act (d.popEP A n l.entry e) e) ∧
      (∀ A n s ws ms, phase2 s (d'.popEP A n l.entry e) e ws ms = phase2 s (d.popEP A n l.entry e) e ws ms) ∧
      (∀ A n ms bs, ((d'.popEP A n l.entry e).commit sys.sig.machines ms bs).world =
        ((d.popEP A n l.entry e).commit sys.sig.machines ms bs).world) := by
    intro d d' hA e
    have hpop := fun A n => Cfg.popEP_approx hA.symm A n l.entry e
    exact ⟨by simp only [Cfg.attemptsOf, hA.2.2.1.1],
      fun A n act s => winners_congr _ (hpop A n).2.1 (hpop A n).1 (hpop A n).2.2.1.2.2.1,
      fun A n s ws ms => phase2_congr _ (hpop A n).2.1 (hpop A n).1 (hpop A n).2.2.1.2.2.1 ws ms,
      fun _ _ _ _ => hA.2.2.1.2.2.1.symm⟩
  have hworld : c'.world = c.world := ha.2.2.1.symm
  cases h with
  | drop hd hr hk hro hw0 hdr =>
    obtain ⟨c1', hro', hA⟩ := hroute hro
    rw [← hnR] at hw0
    obtain ⟨hatt, -⟩ := gen hA _
    refine ⟨_, Step.drop hd (hrdy hr) hk hro' hw0 (by rwa [hatt]), ?_⟩
    exact ⟨rfl, Cfg.popE_approx hA.symm _⟩
  | delay hd hr hk hro hw0 hdr hf hl =>
    obtain ⟨c1', hro', hA⟩ := hroute hro
    rw [← hnR] at hw0
    obtain ⟨hatt, -⟩ := gen hA _
    refine ⟨_, Step.delay hd (hrdy hr) hk hro' hw0 (by rwa [hatt]) (by rwa [hatt]) hl, ?_⟩
    exact ⟨rfl, Cfg.enq_approx (Cfg.popE_approx hA.symm _) _⟩
  | delayTimeErr hd hr hk hro hw0 hdr hf hl =>
    obtain ⟨c1', hro', hA⟩ := hroute hro
    rw [← hnR] at hw0
    obtain ⟨hatt, -⟩ := gen hA _
    exact ⟨_, Step.delayTimeErr hd (hrdy hr) hk hro' hw0 (by rwa [hatt]) (by rwa [hatt]) hl, rfl, hca'⟩
  | @deliverOk c1 e1 ws ms bs w acts c2 c'' hd hr hk hro hdr hnone hw hp2 hs hfit hfill hdup =>
    obtain ⟨c1', hro', hA⟩ := hroute hro
    rw [← hnR] at hfit hfill
    obtain ⟨hatt, hwin, hph, hwd⟩ := gen hA _
    have hpop0 := Cfg.popEP_approx hA (sys.active m) sys.sig.machines l.entry e1
    obtain ⟨c2', hf2, hc2⟩ :=
      (fill_approx (Cfg.withWorld_approx (Cfg.commit_approx hpop0 sys.sig.machines _ _) _) _ _).1 _ hfill
    have hdup2 := hdup
    rw [← hatt] at hdup2
    obtain ⟨c3', hd3, hc3⟩ := Dup.approx hc2 hdup2
    refine ⟨_, Step.deliverOk hd (hrdy hr) hk hro' (by rwa [hatt]) (by rwa [hatt]) (by rw [hwin]; exact hw)
      (by rw [hph, ← hA.2.1]; exact hp2) (by rw [hwd]; exact hs) hfit hf2 hd3, rfl, hc3.symm⟩
  | @deliverErr c1 e1 hd hr hk hro hdr hnone hfail =>
    obtain ⟨c1', hro', hA⟩ := hroute hro
    rw [← hnR] at hfail
    obtain ⟨hatt, hwin, hph, hwd⟩ := gen hA _
    refine ⟨_, Step.deliverErr hd (hrdy hr) hk hro' (by rwa [hatt]) (by rwa [hatt]) ?_, rfl, hca'⟩
    rw [hatt]
    have hpop := Cfg.popE_approx hA.symm l.entry
    have hmach := hpop.2.1
    have hpop0 := Cfg.popEP_approx hA (sys.active m) sys.sig.machines l.entry e1
    cases hfail with
    | winners hw0 hw => exact Fails.winners hw0 ((hwin _ _ _ _).trans hw)
    | phase2 hw0 hw hp2 =>
      exact Fails.phase2 hw0 ((hwin _ _ _ _).trans hw)
        ((hph _ _ _ _ _).trans ((congrArg (phase2 _ _ _ _) hmach).trans hp2))
    | settle hw hp2 hs hfit hfill =>
      have hf2 := (fill_approx (Cfg.withWorld_approx (Cfg.commit_approx hpop0 sys.sig.machines _ _) _) _ _).2 _ hfill
      exact Fails.settle ((hwin _ _ _ _).trans hw)
        ((hph _ _ _ _ _).trans ((congrArg (phase2 _ _ _ _) hmach).trans hp2))
        (by simp only [settle_resolve, settleOut_resolve, resolve_sig] at hs ⊢; rw [hwd]; exact hs) hfit hf2
    | dup hw hp2 hs hfit hfill h0 hl =>
      obtain ⟨c2', hf2, _⟩ :=
        (fill_approx (Cfg.withWorld_approx (Cfg.commit_approx hpop0 sys.sig.machines _ _) _) _ _).1 _ hfill
      exact Fails.dup ((hwin _ _ _ _).trans hw)
        ((hph _ _ _ _ _).trans ((congrArg (phase2 _ _ _ _) hmach).trans hp2))
        (by simp only [settle_resolve, settleOut_resolve, resolve_sig] at hs ⊢; rw [hwd]; exact hs) hfit hf2 h0 hl
  | routeErr hd hr hk hro hw0 =>
    have hro' := ((routeOf_congr (sys := sys) l.entry _ hm ha.2.2.2 ha.2.2.1).2.1 _).mp hro
    rw [← hnR] at hro' hw0
    exact ⟨_, Step.routeErr hd (hrdy hr) hk hro' hw0, rfl, hca'⟩
  | worldOk hd hr hk hs hfit hfill =>
    have hpw := Cfg.popW_approx hca l.entry
    obtain ⟨c2', hf2, hc2⟩ := (fill_approx (Cfg.withWorld_approx hpw _) _ _).1 _ hfill
    have hs' : worldStep sys (c'.popW l.entry) l.entry = _ :=
      (worldStep_congr (c1 := c'.popW l.entry) (c2 := c.popW l.entry) l.entry rfl hworld).trans hs
    exact ⟨_, Step.worldOk hd (hrdy hr) hk hs' hfit hf2, rfl, hc2.symm⟩
  | worldErr hd hr hk hs hfit hfill =>
    have hpw := Cfg.popW_approx hca l.entry
    have hf2 := (fill_approx (Cfg.withWorld_approx hpw _) _ _).2 _ hfill
    have hs' : worldStep sys (c'.popW l.entry) l.entry = _ :=
      (worldStep_congr (c1 := c'.popW l.entry) (c2 := c.popW l.entry) l.entry rfl hworld).trans hs
    exact ⟨_, Step.worldErr hd (hrdy hr) hk hs' hfit hf2, rfl, hca'⟩

end Exegra.Core.Behav
