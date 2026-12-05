import Exegra.Core.Behav.SettleFacts

/-! Every reachable configuration has the shape of the signature, and no step fails with `shape`. -/

namespace Exegra.Core.Behav

/-! ### Shape: every reachable configuration has the shape of the signature -/

/-- `vs` holds one value of each sort of `tys`, in order. -/
def VarsFit (tys : List Ty) (vs : List Val) : Prop :=
  vs.length = tys.length ∧
    ∀ (i : Nat) (h : i < vs.length) (h' : i < tys.length), vs[i].fits tys[i] = true

/-- Machine state `x` has the shape of machine `m`: a control state of `m`, and one value of the
declared sort per variable. -/
def Sig.MShaped (S : Sig) (m : Fin S.machines) (x : MState) : Prop :=
  x.ctrl < (S.states m).length ∧ VarsFit (S.vars m) x.vars

theorem varsFitb_sound : (ts : List Ty) → (vs : List Val) → varsFitb ts vs = true → VarsFit ts vs
  | [], [], _ => ⟨rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | τ :: ts, v :: vs, h => by
    simp only [varsFitb, Bool.and_eq_true] at h
    obtain ⟨hl, hi⟩ := varsFitb_sound ts vs h.2
    refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact h.1
    | succ i => exact hi i (by simpa using h1) (by simpa using h2)
  | [], _ :: _, h => by simp [varsFitb] at h
  | _ :: _, [], h => by simp [varsFitb] at h

/-- A list of machine states has the shape of the signature: one per machine, each shaped. -/
def Sig.Shaped (S : Sig) (ms : List MState) : Prop :=
  ms.length = S.machines ∧ ∀ (m : Fin S.machines) (x : MState), ms[m.val]? = some x → S.MShaped m x

/-- A configuration has the shape of its system's signature. -/
def Cfg.Shaped (sys : Sys) (c : Cfg) : Prop := sys.sig.Shaped c.machines

/-- The configuration of a state (the one before the failing step, for the error state) is
shaped. -/
def State.Shaped (sys : Sys) (s : State) : Prop := s.cfg.Shaped sys

/-- Deciding routes keeps the shape. -/
theorem Cfg.Frame.shaped {sys : Sys} {c c1 : Cfg} (hf : c.Frame c1) (hs : sys.sig.Shaped c.machines) :
    sys.sig.Shaped c1.machines := by
  refine ⟨hf.length.trans hs.1, fun m x hx => ?_⟩
  have hl : m.val < c.machines.length := by rw [← hf.length]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨y, hy⟩ : ∃ y, c.machines[m.val]? = some y := ⟨_, List.getElem?_eq_getElem hl⟩
  have hc := congrArg (fun l => l[m.val]?) hf.2
  simp only [List.getElem?_map, hx, hy, Option.map_some, Option.some.injEq, MState.core, Prod.mk.injEq] at hc
  have := hs.2 m y hy
  unfold Sig.MShaped at this ⊢
  rw [hc.1, hc.2]; exact this



/-- An act whose machine state, if it brings one, has the shape of its machine. -/
def Act.Fits (S : Sig) : Act → Prop
  | .inst (.restart m _ x) => ∀ j : Fin S.machines, j.val = m → S.MShaped j x
  | _ => True

theorem Sig.Shaped.setAt {S : Sig} {ms : List MState} (h : S.Shaped ms) {m : Nat} {x : MState}
    (hx : ∀ j : Fin S.machines, j.val = m → S.MShaped j x) : S.Shaped (ms.set m x) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun m' y hy => ?_⟩
  by_cases hm : m = m'.val
  · have hl : m < ms.length := by rw [h.1, hm]; exact m'.isLt
    rw [hm, List.getElem?_set_self (hm ▸ hl)] at hy
    cases hy
    exact hx m' hm.symm
  · rw [List.getElem?_set_ne hm] at hy
    exact h.2 m' y hy

theorem crashOne_shaped {S : Sig} {c c' : Cfg} {fi m : Nat} {r : Option Nat} {b : Bool}
    (h : c.crashOne fi m r = .ok (c', b)) (hs : S.Shaped c.machines) : S.Shaped c'.machines := by
  unfold Cfg.crashOne at h
  split at h
  · rename_i x hx
    have hfx : ∀ j : Fin S.machines, j.val = m → S.MShaped j { x with up := false, inc := x.inc + 1 } := by
      intro j hj; subst hj; exact hs.2 j x hx
    split at h
    · split at h
      · cases h; exact hs.setAt hfx
      · split at h
        · cases h
        · cases h; exact hs.setAt hfx
    · cases h; exact hs
  · cases h; exact hs

theorem crashAll_shaped {S : Sig} {fi : Nat} {r : Option Nat} : (ms : List Nat) → {c c' : Cfg} → {any b : Bool} →
    c.crashAll fi r ms any = .ok (c', b) → S.Shaped c.machines → S.Shaped c'.machines
  | [], c, c', any, b, h, hs => by
    simp only [Cfg.crashAll, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hs
  | m :: ms, c, c', any, b, h, hs => by
    simp only [Cfg.crashAll] at h
    split at h
    · cases h
    · rename_i c1 b1 h1
      exact crashAll_shaped ms h (crashOne_shaped h1 hs)

theorem instOp_shaped {S : Sig} {c c' : Cfg} {o : IOp} (h : c.instOp o = .ok c') (hs : S.Shaped c.machines)
    (hf : (Act.inst o).Fits S) : S.Shaped c'.machines := by
  cases o with
  | crash fi ms r n =>
    simp only [Cfg.instOp] at h
    split at h
    · cases h
    · rename_i c1 any h1
      have h1s := crashAll_shaped ms h1 hs
      split at h
      · split at h
        · cases h; exact h1s
        · cases h; exact h1s
      · cases h; exact h1s
  | restart m k x =>
    simp only [Cfg.instOp] at h
    split at h
    · split at h
      · cases h
        refine hs.setAt (fun j hj => ?_)
        have := hf j hj
        exact this
      · cases h; exact hs
    · cases h; exact hs

theorem fill_shaped {S : Sig} : {c c' : Cfg} → {acts : List Act} → {ds : List Nat} → fill c acts ds = .ok c' →
    S.Shaped c.machines → (∀ a ∈ acts, a.Fits S) → S.Shaped c'.machines
  | c, c', [], ds, h, hs, _ => by simp only [fill] at h; cases h; exact hs
  | c, c', .inst o :: as, ds, h, hs, ha => by
    simp only [fill] at h
    split at h
    · cases h
    · rename_i c1 h1
      exact fill_shaped h (instOp_shaped h1 hs (ha _ List.mem_cons_self)) (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .put e :: as, ds, h, hs, ha => by
    simp only [fill] at h
    exact fill_shaped h hs (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .prop l k ord _ m :: as, ds, h, hs, ha => by
    simp only [fill] at h
    split at h
    · cases h
    · refine fill_shaped h ?_ (fun a h' => ha a (List.mem_cons_of_mem _ h'))
      unfold Cfg.propagate; split <;> exact hs
  | c, c', .ins _ _ _ e :: as, ds, h, hs, ha => by
    simp only [fill] at h
    exact fill_shaped h hs (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .hole ri r dm waited num den :: as, ds, h, hs, ha => by
    simp only [fill] at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact fill_shaped h hs (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .rm ri rid :: as, ds, h, hs, ha => by
    simp only [fill] at h
    exact fill_shaped h hs (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .note _ :: as, ds, h, hs, ha => by
    simp only [fill] at h
    exact fill_shaped h hs (fun a h' => ha a (List.mem_cons_of_mem _ h'))
  | c, c', .fail _ :: as, ds, h, hs, ha => by simp only [fill] at h; cases h

theorem fitsAt_sound {sys : Sys} {m : Nat} {x : MState} (h : sys.fitsAt m x = true) :
    ∀ j : Fin sys.sig.machines, j.val = m → sys.sig.MShaped j x := by
  intro j hj
  simp only [Sys.fitsAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨j', -, ⟨hj', hc⟩, hv⟩ := h
  have : j' = j := Fin.ext (hj'.trans hj.symm)
  subst this
  exact ⟨hc, varsFitb_sound _ _ hv⟩

/-- The machine state a world step brings back has the shape of its machine. -/
theorem worldStep_fits (sys : Sys) (c0 : Cfg) (e : Entry) : ∀ a ∈ (worldStep sys c0 e).2, a.Fits sys.sig := by
  intro a ha
  by_cases hi : a.isInst = true
  · have hm := worldStep_inst ha hi
    unfold Sys.instActs at hm
    revert hm
    repeat' split
    all_goals first
      | (intro hm; simp only [List.mem_singleton] at hm; subst hm; simp only [Act.Fits]
         exact fitsAt_sound ‹_›)
      | (intro hm; simp only [List.mem_singleton] at hm; subst hm; trivial)
      | simp
  · cases a <;> simp_all [Act.isInst, Act.Fits]

theorem at?_of_lt {β : Type} {l : List β} {i : Nat} (h : i < l.length) : at? l i = .ok l[i] := by
  simp [at?, List.getElem?_eq_getElem h]

theorem Sig.Shaped.get {S : Sig} {ms : List MState} (h : S.Shaped ms) (m : Fin S.machines) :
    ∃ x, ms[m.val]? = some x ∧ S.MShaped m x := by
  have hl : m.val < ms.length := by rw [h.1]; exact m.isLt
  exact ⟨ms[m.val], List.getElem?_eq_getElem hl, h.2 m _ (List.getElem?_eq_getElem hl)⟩

theorem Sig.Shaped.set {S : Sig} {ms : List MState} (h : S.Shaped ms) {m : Fin S.machines}
    {x : MState} (hx : S.MShaped m x) : S.Shaped (ms.set m.val x) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun m' y hy => ?_⟩
  by_cases hm : m.val = m'.val
  · have hl : m.val < ms.length := by rw [h.1]; exact m.isLt
    rw [← hm, List.getElem?_set_self hl] at hy
    cases hy
    have : m = m' := Fin.ext hm
    subst this; exact hx
  · rw [List.getElem?_set_ne hm] at hy
    exact h.2 m' y hy

theorem Val.check_fits {τ : Ty} {v x : Val} (h : Val.check τ v = .ok x) : x.fits τ = true := by
  unfold Val.check at h
  split at h
  · cases h; assumption
  · split at h <;> cases h

theorem Val.check_ne_shape (τ : Ty) (v : Val) : Val.check τ v ≠ .error .shape := by
  unfold Val.check
  split
  · intro h; cases h
  · split <;> intro h <;> cases h

theorem VarsFit.set {tys : List Ty} {vs : List Val} (h : VarsFit tys vs) {i : Nat}
    (hi : i < tys.length) {x : Val} (hx : x.fits tys[i] = true) : VarsFit tys (vs.set i x) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun j hj hj' => ?_⟩
  by_cases hij : i = j
  · subst hij; simp [hx]
  · rw [List.getElem_set_ne hij]
    exact h.2 j (by rw [List.length_set] at hj; exact hj) hj'

/-- Effects keep the machine's variables of their declared sorts. -/
theorem runEffects_fit {S : Sig} {me : Fin S.machines} {c : Cfg} {e : Entry} :
    (effs : List (Effect S me)) → (own : MState) → (r : MState × Out) →
    VarsFit (S.vars me) own.vars → runEffects c e effs own = .ok r → VarsFit (S.vars me) r.1.vars
  | [], own, r, hf, h => by simp only [runEffects] at h; cases h; exact hf
  | .set v rhs :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i x hx
        split at h
        · refine runEffects_fit rest _ r ?_ h
          have hfx := Val.check_fits hx
          rw [List.get_eq_getElem] at hfx
          exact hf.set v.isLt hfx
        · cases h
  | .emit ev after pl :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i st outs tn hr
          cases h
          exact runEffects_fit rest own (st, outs, tn) hf hr
  | .timer n after ev pl :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i st outs tn hr
          cases h
          exact runEffects_fit rest own (st, outs, tn) hf hr
  | .cancel n :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · rename_i st outs tn hr
      cases h
      exact runEffects_fit rest own (st, outs, tn) hf hr
  | .reply ev after pl :: rest, own, r, hf, h => by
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
            exact runEffects_fit rest own (st, outs, tn) hf hr
  | .request _ _ _ _ _ _ _ _ _ pl :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i st outs tn hr
          cases h
          exact runEffects_fit rest own (st, outs, tn) hf hr
  | .release _ _ _ _ :: rest, own, r, hf, h => by
    simp only [runEffects] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i st outs tn hr
        cases h
        exact runEffects_fit rest own (st, outs, tn) hf hr
  | .send _ _ _ _ _ _ _ :: rest, own, r, hf, h => by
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
            exact runEffects_fit rest own (st, outs, tn) hf hr

/-- Firing a winner keeps its machine shaped. -/
theorem fireOne_shaped {sys : Sys} {c : Cfg} {e : Entry} {w : Winner sys} {own : MState}
    {r : MState × Out} (hs : sys.sig.MShaped w.mach own) (h : fireOne sys c e w own = .ok r) :
    sys.sig.MShaped w.mach r.1 := by
  simp only [fireOne] at h
  split at h
  · cases h
  · rename_i st outs hr
    cases h
    exact ⟨((sys.trans w.mach).get w.idx).dst.isLt, runEffects_fit _ own (st, outs) hs.2 hr⟩

/-- Phase 2 keeps the machines shaped. -/
theorem phase2_shaped {sys : Sys} {c : Cfg} {e : Entry} :
    (ws : List (Winner sys)) → (ms : List MState) → (r : List MState × Emitted) →
    sys.sig.Shaped ms → phase2 sys c e ws ms = .ok r → sys.sig.Shaped r.1
  | [], ms, r, hs, h => by simp only [phase2] at h; cases h; exact hs
  | w :: ws, ms, r, hs, h => by
    simp only [phase2] at h
    split at h
    · cases h
    · rename_i own ho
      split at h
      · cases h
      · rename_i st out hf
        split at h
        · cases h
        · rename_i ms' outs hr
          cases h
          have hown := hs.2 w.mach own ho
          exact phase2_shaped ws _ (ms', outs) (hs.set (fireOne_shaped (r := (st, out)) hown hf)) hr

/-- A successful delivery keeps the configuration shaped. -/
theorem deliver_shaped {sys : Sys} {mask : List Bool} {c c' : Cfg} {k : Nat} {wds : List Nat}
    (hs : c.Shaped sys) (h : deliverAt sys mask c k wds = some (.ok c')) : c'.Shaped sys := by
  obtain ⟨e, c1, e1, wr, _, _, hfr, _, hf⟩ := deliver_ok_form h
  have hs1 : c1.Shaped sys := hfr.shaped hs
  rcases hf with (rfl | ⟨_, _, _, _, rfl⟩ | ⟨ws, ms, bs, c2, hp, hfill, rfl | ⟨_, _, _, _, rfl⟩⟩) | hw
  · exact hs1
  · exact hs1
  · have := (fill_frame (noInst_of_ok (settleOut_ok _ _ _ _ _ (phase2_out_times hp _))) hfill).1
    unfold Cfg.Shaped; rw [this]; exact phase2_shaped ws c1.machines (ms, bs) hs1 hp
  · have := (fill_frame (noInst_of_ok (settleOut_ok _ _ _ _ _ (phase2_out_times hp _))) hfill).1
    unfold Cfg.Shaped; simp only [Cfg.enq]; rw [this]; exact phase2_shaped ws c1.machines (ms, bs) hs1 hp
  · exact fill_shaped hw hs (worldStep_fits _ _ _)

/-- **Shape is invariant.** From a shaped initial configuration, every reachable state is shaped:
each machine has a control state of its own and one value of the declared sort per variable. -/
theorem shaped_invariant (sys : Sys) (h : sys.init.Shaped sys) :
    (Sys.lts sys).Invariant (fun s => s.Shaped sys) := by
  refine LTS.safe_of_inductive (I := fun s => s.Shaped sys) ⟨?_, ?_⟩ (fun _ h => h)
  · intro s hs
    obtain ⟨mask, _, rfl⟩ := hs
    exact h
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
        | ok c' => cases hst'; exact deliver_shaped (sys := sys.resolve l.draws) hs hd

/-! ### From a shaped configuration no step fails with `shape` -/

theorem checked_ne_shape (τ : ATy) (a b r : Int) : checked τ a b r ≠ .error .shape := by
  unfold checked
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · split <;> intro h <;> cases h

/-- An untyped rational result fails only with `operand` or `overflow`. -/
theorem ratChecked_ne {a b r : Rat} {e : Err} (h1 : e ≠ .operand) (h2 : e ≠ .overflow) :
    ratChecked a b r ≠ .error e := by
  unfold ratChecked
  split
  · intro h; cases h; exact h1 rfl
  · split
    · intro h; cases h; exact h1 rfl
    · split
      · intro h; cases h
      · intro h; cases h; exact h2 rfl

/-- Untyped rational arithmetic fails only with `operand`, `overflow` or `divZero`. -/
theorem ratApply_ne {op : AOp} {a b : Rat} {e : Err} (h1 : e ≠ .operand) (h2 : e ≠ .overflow)
    (h3 : e ≠ .divZero) : ratApply op a b ≠ .error e := by
  cases op <;> simp only [ratApply]
  all_goals first
    | exact ratChecked_ne h1 h2
    | (split
       · intro h; cases h; exact h3 rfl
       · exact ratChecked_ne h1 h2)

theorem AOp.apply_ne_shape (op : AOp) (τ : ATy) (a b : Int) : op.apply τ a b ≠ .error .shape := by
  cases op <;> simp only [AOp.apply]
  · exact checked_ne_shape _ _ _ _
  · exact checked_ne_shape _ _ _ _
  · exact checked_ne_shape _ _ _ _
  · split
    · intro h; cases h
    · split
      · split
        · exact checked_ne_shape _ _ _ _
        · exact ratChecked_ne (by decide) (by decide)
      · exact checked_ne_shape _ _ _ _
  · split
    · intro h; cases h
    · exact checked_ne_shape _ _ _ _

theorem arithVals_ne_shape (op : AOp) (τ : ATy) (x y : Val) : arithVals op τ x y ≠ .error .shape := by
  unfold arithVals
  split
  · exact AOp.apply_ne_shape _ _ _ _
  · split
    · split
      · exact ratApply_ne (by decide) (by decide) (by decide)
      · intro h; cases h
    · intro h; cases h

theorem UOp.apply_ne_shape (op : UOp) (v : Val) : op.apply v ≠ .error .shape := by
  unfold UOp.apply
  split
  · exact checked_ne_shape _ _ _ _
  · exact ratChecked_ne (by decide) (by decide)
  all_goals (intro h; cases h)

theorem BOp.apply_ne_shape (op : BOp) (v w : Val) : op.apply v w ≠ .error .shape := by
  unfold BOp.apply
  split
  · exact arithVals_ne_shape _ _ _ _
  all_goals (repeat' split)
  all_goals (intro h; cases h)

theorem ne_shape_of {α β : Type} {x : Except Err α} {err : Err} (hx : x ≠ .error .shape)
    (h : x = .error err) : (Except.error err : Except Err β) ≠ .error .shape := by
  intro h'; injection h' with h'; subst h'; exact hx h

/-- What evaluation needs to read no state past its end: the snapshot is shaped, and the own
machine has one value per declared variable. -/
def Ctx.Shaped (S : Sig) (me : Fin S.machines) (cx : Ctx) : Prop :=
  S.Shaped cx.snap ∧ cx.own.vars.length = (S.vars me).length

theorem countIn_ne_shape {S : Sig} {snap : List MState} (hs : S.Shaped snap) (name : String) :
    (g : List (Fin S.machines)) → countIn S snap name g ≠ .error .shape
  | [] => by simp [countIn]
  | m :: g => by
    obtain ⟨x, hx, hxs⟩ := hs.get m
    have hl : m.val < snap.length := by rw [hs.1]; exact m.isLt
    have hxe : snap[m.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    simp only [countIn, at?_of_lt hl, hxe, at?_of_lt hxs.1]
    have ih := countIn_ne_shape hs name g
    cases h : countIn S snap name g with
    | error e => intro h'; injection h' with h'; subst h'; exact ih h
    | ok k => simp

theorem intsIn_ne_shape {S : Sig} {snap : List MState} (hs : S.Shaped snap) :
    (g : List ((m : Fin S.machines) × Fin (S.vars m).length)) → intsIn snap g ≠ .error .shape
  | [] => by simp [intsIn]
  | p :: g => by
    obtain ⟨x, hx, hxs⟩ := hs.get p.1
    have hl : p.1.val < snap.length := by rw [hs.1]; exact p.1.isLt
    have hxe : snap[p.1.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    have hv : p.2.val < x.vars.length := by rw [hxs.2.1]; exact p.2.isLt
    simp only [intsIn, at?_of_lt hl, hxe, at?_of_lt hv]
    have ih := intsIn_ne_shape hs g
    cases h0 : (x.vars[p.2.val]).num? with
    | none => intro h'; cases h'
    | some n =>
      cases h : intsIn snap g with
      | error e => simp only []; intro h'; injection h' with h'; subst h'; exact ih h
      | ok ns => simp

theorem oneIn_ne_shape {S : Sig} {snap : List MState} (hs : S.Shaped snap) :
    (g : List ((m : Fin S.machines) × Option (Fin (S.vars m).length))) → oneIn S snap g ≠ .error .shape
  | [] => by simp [oneIn]
  | p :: g => by
    obtain ⟨x, hx, hxs⟩ := hs.get p.1
    have hl : p.1.val < snap.length := by rw [hs.1]; exact p.1.isLt
    have hxe : snap[p.1.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    have ih := oneIn_ne_shape hs g
    have hv : ∃ v, oneAt S p.1 x p.2 = .ok v := by
      cases hp : p.2 with
      | some v =>
        have hv : v.val < x.vars.length := by rw [hxs.2.1]; exact v.isLt
        exact ⟨x.vars[v.val], by simp only [oneAt, at?_of_lt hv]⟩
      | none => exact ⟨.str ((S.states p.1)[x.ctrl]'hxs.1), by simp only [oneAt, at?_of_lt hxs.1]⟩
    obtain ⟨v, hv⟩ := hv
    simp only [oneIn, at?_of_lt hl, hxe, hv]
    cases h : oneIn S snap g with
    | error e => simp only []; intro h'; injection h' with h'; subst h'; exact ih h
    | ok ns => simp

theorem AggOp.apply_ne_shape (op : AggOp) (vs : List Val) : op.apply vs ≠ .error .shape := by
  unfold AggOp.apply
  split
  · rename_i ns _
    cases op <;> cases ns <;> simp only [AggOp.applyInt] <;>
      first | exact Val.check_ne_shape _ _ | (intro h; cases h)
  · generalize vs.filterMap Val.num? = ns
    cases op <;> cases ns <;> simp only [AggOp.applyRat] <;>
      first | exact Val.check_ne_shape _ _ | (intro h; cases h)

theorem Ref.eval_ne_shape {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Shaped S me) :
    (r : Ref S me) → r.eval cx ≠ .error .shape
  | .own v => by
    simp only [Ref.eval]
    rw [at?_of_lt (by rw [hcx.2]; exact v.isLt)]
    intro h; cases h
  | .other m v => by
    obtain ⟨x, hx, hxs⟩ := hcx.1.get m
    have hl : m.val < cx.snap.length := by rw [hcx.1.1]; exact m.isLt
    have hxe : cx.snap[m.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    simp only [Ref.eval, at?_of_lt hl, hxe]
    rw [at?_of_lt (by rw [hxs.2.1]; exact v.isLt)]
    intro h; cases h
  | .state m => by
    obtain ⟨x, hx, hxs⟩ := hcx.1.get m
    have hl : m.val < cx.snap.length := by rw [hcx.1.1]; exact m.isLt
    have hxe : cx.snap[m.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    simp only [Ref.eval, at?_of_lt hl, hxe, at?_of_lt hxs.1]
    intro h; cases h
  | .field f τ => by
    simp only [Ref.eval]
    split
    · intro h; cases h
    · split <;> intro h <;> cases h
  | .time => by simp [Ref.eval]
  | .count g name => by
    simp only [Ref.eval]
    cases h : countIn S cx.snap name g with
    | ok k => simp
    | error e =>
      simp only []; intro h'; injection h' with h'; subst h'; exact countIn_ne_shape hcx.1 name g h
  | .agg op g => by
    simp only [Ref.eval]
    cases h : intsIn cx.snap g with
    | ok ns => exact AggOp.apply_ne_shape op ns
    | error e =>
      simp only []; intro h'; injection h' with h'; subst h'; exact intsIn_ne_shape hcx.1 g h
  | .absent _ => by simp [Ref.eval]
  | .res r q => by
    simp only [Ref.eval]
    split
    · exact Val.check_ne_shape _ _
    · intro h; cases h
  | .one g _ => by
    have := oneIn_ne_shape hcx.1 g
    simp only [Ref.eval]
    split
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · rename_i e he; intro h; injection h with h; subst h; exact this he
  | .uniq g => by
    have := oneIn_ne_shape hcx.1 g
    simp only [Ref.eval]
    split
    · intro h; cases h
    · intro h; cases h
    · rename_i e he; intro h; injection h with h; subst h; exact this he
  | .key τ => by
    simp only [Ref.eval]
    repeat' split
    all_goals intro h; cases h

theorem Expr.eval_ne_shape {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Shaped S me) :
    (x : Expr S me) → x.eval cx ≠ .error .shape
  | .val v => by simp [Expr.eval]
  | .ref r => by simp only [Expr.eval]; exact Ref.eval_ne_shape hcx r
  | .un op a => by
    have iha := Expr.eval_ne_shape hcx a
    simp only [Expr.eval]
    split
    · exact UOp.apply_ne_shape _ _
    · rename_i err hr; exact ne_shape_of (iha) hr
  | .bin op a b => by
    have iha := Expr.eval_ne_shape hcx a
    have ihb := Expr.eval_ne_shape hcx b
    cases op <;> simp only [Expr.eval]
    all_goals
      repeat' split
      all_goals first
        | exact BOp.apply_ne_shape _ _ _
        | (intro h; injection h with h; subst h; first | exact iha ‹_› | exact ihb ‹_›)
        | (intro h; cases h)

theorem evalPayload_ne_shape {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Shaped S me) :
    (pl : List (Nat × Expr S me)) → evalPayload cx pl ≠ .error .shape
  | [] => by simp [evalPayload]
  | (f, x) :: rest => by
    simp only [evalPayload]
    split
    · rename_i err hr; exact ne_shape_of (Expr.eval_ne_shape hcx x) hr
    · split
      · rename_i err hr; exact ne_shape_of (evalPayload_ne_shape hcx rest) hr
      · intro h; cases h

theorem sizeOfVal_err {chk : Bool} {ev : Nat} {v : Val} {err : Err} {n : Nat}
    (h : sizeOfVal chk ev v = .error err) : err = .size ev v := by
  unfold sizeOfVal at h
  split at h
  · split at h <;> cases h; rfl
  · cases h; rfl

theorem sizeOfE_ne_shape {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Shaped S me) (ev : Nat)
    (chk : Bool) : (sz : Option (Expr S me)) → sizeOfE cx ev chk sz ≠ .error .shape
  | none => by simp [sizeOfE]
  | some x => by
    simp only [sizeOfE]
    split
    · rename_i err hr; exact ne_shape_of (Expr.eval_ne_shape hcx x) hr
    · intro h; cases sizeOfVal_err (n := 0) h

theorem unitsOfVal_err {res : Nat} {v : Val} {err : Err}
    (h : unitsOfVal res v = .error err) : err = .units res v := by
  unfold unitsOfVal at h
  split at h
  · split at h <;> cases h; rfl
  · cases h; rfl

theorem unitsOfE_ne_shape {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Shaped S me) (res units : Nat) :
    (ux : Option (Expr S me)) → unitsOfE cx res units ux ≠ .error .shape
  | none => by simp [unitsOfE]
  | some x => by
    simp only [unitsOfE]
    split
    · rename_i err hr; exact ne_shape_of (Expr.eval_ne_shape hcx x) hr
    · intro h; cases unitsOfVal_err h

theorem delayVal_err {name scale : Nat} {v : Val} {err : Err} (h : delayVal name scale v = .error err) :
    err = .delay name v ∨ err = .delayBound name := by
  unfold delayVal at h
  split at h
  · split at h
    · split at h
      · cases h
      · cases h; exact .inr rfl
    · cases h; exact .inl rfl
  · cases h; exact .inl rfl

theorem Delay.eval_ne_shape {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Shaped S me) (name : Nat) :
    (d : Delay S me) → d.eval cx name ≠ .error .shape
  | .fixed _ => by simp [Delay.eval]
  | .expr x _ => by
    simp only [Delay.eval]
    split
    · rename_i err hr; exact ne_shape_of (Expr.eval_ne_shape hcx x) hr
    · intro h; rcases delayVal_err h with h | h <;> cases h

theorem replyTo_err {rep : Bool} {e : Entry} {err : Err} (h : replyTo rep e = .error err) :
    err = .noRequester := by
  unfold replyTo at h
  split at h
  · split at h <;> cases h; rfl
  · cases h

theorem runEffects_ne_shape {S : Sig} {me : Fin S.machines} {c : Cfg} {e : Entry}
    (hsnap : S.Shaped c.machines) :
    (effs : List (Effect S me)) → (own : MState) → own.vars.length = (S.vars me).length →
    runEffects c e effs own ≠ .error .shape
  | [], own, _ => by simp [runEffects]
  | .set v rhs :: rest, own, hl => by
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_shape_of (Expr.eval_ne_shape ⟨hsnap, hl⟩ rhs) hr
    · split
      · rename_i err hr; exact ne_shape_of (Val.check_ne_shape _ _) hr
      · have hv : v.val < own.vars.length := by rw [hl]; exact v.isLt
        simp only [hv, ↓reduceIte]
        exact runEffects_ne_shape hsnap rest _ (by simp only [List.length_set]; exact hl)
  | .emit ev after pl :: rest, own, hl => by
    simp only [runEffects]
    split
    · intro h; cases h
    · split
      · rename_i err hr; exact ne_shape_of (evalPayload_ne_shape ⟨hsnap, hl⟩ pl) hr
      · split
        · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
        · intro h; cases h
  | .timer n after ev pl :: rest, own, hl => by
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_shape_of (Delay.eval_ne_shape ⟨hsnap, hl⟩ n after) hr
    split
    · intro h; cases h
    · split
      · rename_i err hr; exact ne_shape_of (evalPayload_ne_shape ⟨hsnap, hl⟩ pl) hr
      · split
        · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
        · intro h; cases h
  | .cancel n :: rest, own, hl => by
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
    · intro h; cases h
  | .reply ev after pl :: rest, own, hl => by
    simp only [runEffects]
    split
    · intro h; cases h
    · split
      · rename_i err hr; exact ne_shape_of (evalPayload_ne_shape ⟨hsnap, hl⟩ pl) hr
      · split
        · intro h; cases h
        · split
          · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
          · intro h; cases h
  | .request res _ units ux _ _ _ _ _ pl :: rest, own, hl => by
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_shape_of (unitsOfE_ne_shape ⟨hsnap, hl⟩ res units ux) hr
    · split
      · rename_i err hr; exact ne_shape_of (evalPayload_ne_shape ⟨hsnap, hl⟩ pl) hr
      · split
        · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
        · intro h; cases h
  | .release res _ units ux :: rest, own, hl => by
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_shape_of (unitsOfE_ne_shape ⟨hsnap, hl⟩ res units ux) hr
    · split
      · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
      · intro h; cases h
  | .send ev _ _ _ sz chk pl :: rest, own, hl => by
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_shape_of (sizeOfE_ne_shape ⟨hsnap, hl⟩ ev chk sz) hr
    · split
      · rename_i err hr; exact ne_shape_of (evalPayload_ne_shape ⟨hsnap, hl⟩ pl) hr
      · split
        · rename_i err hr; intro h; injection h with h; subst h; cases replyTo_err hr
        · split
          · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap rest own hl) hr
          · intro h; cases h

theorem fireOne_ne_shape {sys : Sys} {c : Cfg} {e : Entry} {w : Winner sys} {own : MState}
    (hsnap : sys.sig.Shaped c.machines) (hl : own.vars.length = (sys.sig.vars w.mach).length) :
    fireOne sys c e w own ≠ .error .shape := by
  simp only [fireOne]
  split
  · rename_i err hr; exact ne_shape_of (runEffects_ne_shape hsnap _ own hl) hr
  · intro h; cases h

theorem phase2_ne_shape {sys : Sys} {c : Cfg} {e : Entry} (hsnap : sys.sig.Shaped c.machines) :
    (ws : List (Winner sys)) → (ms : List MState) → sys.sig.Shaped ms →
    phase2 sys c e ws ms ≠ .error .shape
  | [], ms, _ => by simp [phase2]
  | w :: ws, ms, hs => by
    obtain ⟨own, ho, hown⟩ := hs.get w.mach
    simp only [phase2, ho]
    split
    · rename_i err hr; exact ne_shape_of (fireOne_ne_shape hsnap hown.2.1) hr
    · rename_i st out hf
      split
      · rename_i err hr
        exact ne_shape_of (phase2_ne_shape hsnap ws _ (hs.set (fireOne_shaped (r := (st, out)) hown hf))) hr
      · intro h; cases h

theorem scan_ne_shape {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    {m : Fin sys.sig.machines} {own : MState}
    (hsnap : sys.sig.Shaped c.machines) (hl : own.vars.length = (sys.sig.vars m).length) :
    (is : List (Fin (sys.trans m).length)) → scan sys act c e m own is ≠ .error .shape
  | [] => by simp [scan]
  | i :: is => by
    have ih := scan_ne_shape (act := act) (e := e) hsnap hl is
    simp only [scan]
    split
    · split
      · exact ih
      · split
        · split
          · exact ih
          · intro h; cases h
        · exact ih
        · intro h; cases h
        · rename_i err hr; exact ne_shape_of (Expr.eval_ne_shape ⟨hsnap, hl⟩ _) hr
    · exact ih

theorem winnersOf_ne_shape {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    (hsnap : sys.sig.Shaped c.machines) :
    (ms : List (Fin sys.sig.machines)) → winnersOf sys act c e ms ≠ .error .shape
  | [] => by simp [winnersOf]
  | m :: ms => by
    obtain ⟨own, ho, hown⟩ := hsnap.get m
    have hl : m.val < c.machines.length := by rw [hsnap.1]; exact m.isLt
    have hoe : c.machines[m.val] = own := by
      rw [List.getElem?_eq_getElem hl] at ho; exact Option.some.inj ho
    simp only [winnersOf, choose, at?_of_lt hl, hoe]
    split
    · rename_i err hr
      split at hr
      · rename_i err' hr'; cases hr; exact ne_shape_of (scan_ne_shape hsnap hown.2.1 _) hr'
      · cases hr
      · cases hr
    · split
      · rename_i err hr; exact ne_shape_of (winnersOf_ne_shape hsnap ms) hr
      · intro h; cases h

theorem winners_ne_shape {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    (hsnap : sys.sig.Shaped c.machines) : winners sys act c e ≠ .error .shape := by
  rw [winners_eq]; exact winnersOf_ne_shape hsnap _

/-- **No step from a shaped configuration fails with `shape`.** -/
theorem deliver_ne_shape {sys : Sys} {mask : List Bool} {c : Cfg} (hs : c.Shaped sys) (k : Nat)
    (wds : List Nat) : deliverAt sys mask c k wds ≠ some (.error .shape) := by
  intro h
  obtain ⟨e, _, _, hf⟩ := deliver_error_form h
  rcases hf with hf | ⟨_, hr | hr⟩ | ⟨c1, e1, hfr, _, ⟨act, hw⟩ | ⟨ws, hp⟩⟩
  · exact hf.ne_shape rfl
  · cases hr
  · cases hr
  · exact winners_ne_shape (c := c1.popP (sys.active mask) sys.sig.machines k e1) (hfr.shaped hs) hw
  · exact phase2_ne_shape (c := c1.popP (sys.active mask) sys.sig.machines k e1) (hfr.shaped hs) ws c1.machines (hfr.shaped hs) hp

/-- The initial configuration under every mask has the machines of `sys.init`. -/
theorem initCfg_machines (sys : Sys) (mask : List Bool) : (sys.initCfg mask).machines = sys.init.machines :=
  rfl

/-- **`shape` is unreachable from a shaped initial configuration**: no step from a reachable
configuration fails with `shape`. -/
theorem shape_unreachable (sys : Sys) (h : sys.init.Shaped sys) {m : List Bool} {c : Cfg}
    (hr : (Sys.lts sys).Reach (.run m c)) (l : Label) : deliver sys m c l ≠ some (.error .shape) := by
  intro hd
  unfold deliver at hd
  split at hd
  · split at hd
    · cases hd
    · exact deliver_ne_shape (sys := sys.resolve l.draws) (shaped_invariant sys h _ hr) _ _ hd
  · cases hd

end Exegra.Core.Behav
