import Exegra.Core.Behav.Shape

/-! The static sort of an expression is sound for evaluation. -/

namespace Exegra.Core.Behav

/-! ### The static sort of an expression is sound for evaluation -/

/-- What evaluation needs for values to fit their static sorts: the snapshot is shaped, the own
variables hold values of their declared sorts, and the time is within `maxSafe` (the sort of
`.time`; the bound on time is M2.2's). -/
def Ctx.Typed (S : Sig) (me : Fin S.machines) (cx : Ctx) : Prop :=
  S.Shaped cx.snap ∧ VarsFit (S.vars me) cx.own.vars ∧ (cx.time : Int) ≤ maxSafe

theorem checked_fits {τ : ATy} {a b r : Int} {v : Val} (h : checked τ a b r = .ok v) :
    v.fits τ.ty = true := by
  unfold checked at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hr
        cases h
        rw [ATy.holds_eq] at hr
        cases τ <;> exact hr
      · cases h

/-- A rational in the range of untyped numbers is a value of their sort. -/
theorem Val.ofRat_fits {r : Rat} (h : inSafe r = true) : (Val.ofRat r).fits Ty.num = true := by
  unfold Val.ofRat
  split
  · rename_i hd
    have hr : (r.num : Rat) = r := Rat.ext rfl (id (Eq.symm hd))
    simp only [inSafe, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Val.fits, Bool.and_eq_true, decide_eq_true_eq]
    rw [← hr] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : ((-maxSafe : Int) : Rat) ≤ (r.num : Rat) := by rw [Rat.intCast_neg]; exact h1
    exact ⟨Rat.intCast_le_intCast.mp h1', Rat.intCast_le_intCast.mp h2⟩
  · simpa [Val.fits] using h

theorem ratChecked_fits {a b r : Rat} {v : Val} (h : ratChecked a b r = .ok v) :
    v.fits Ty.num = true := by
  unfold ratChecked at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hr; cases h; exact Val.ofRat_fits hr
      · cases h

theorem ratApply_fits {op : AOp} {a b : Rat} {v : Val} (h : ratApply op a b = .ok v) :
    v.fits Ty.num = true := by
  cases op <;> simp only [ratApply] at h
  all_goals first
    | exact ratChecked_fits h
    | (split at h
       · cases h
       · exact ratChecked_fits h)

theorem AOp.apply_fits {op : AOp} {τ : ATy} {a b : Int} {v : Val} (h : op.apply τ a b = .ok v) :
    v.fits τ.ty = true := by
  cases op <;> simp only [AOp.apply] at h
  all_goals
    repeat' split at h
    all_goals first
      | exact checked_fits h
      | exact ratChecked_fits h
      | cases h

theorem UOp.apply_neg_fits {σ : ATy} {w v : Val} (h : UOp.apply (.neg σ) w = .ok v) :
    v.fits σ.ty = true := by
  cases w
  all_goals (cases σ <;> simp only [UOp.apply] at h)
  all_goals first
    | exact checked_fits h
    | exact ratChecked_fits h
    | cases h

theorem UOp.apply_not_fits {w v : Val} (h : UOp.apply .not w = .ok v) : v.fits .bool = true := by
  cases w <;> simp only [UOp.apply] at h
  all_goals first
    | (cases h; rfl)
    | cases h

theorem BOp.apply_arith_fits {op : AOp} {σ : ATy} {x y v : Val}
    (h : BOp.apply (.arith op σ) x y = .ok v) : v.fits σ.ty = true := by
  simp only [BOp.apply] at h
  unfold arithVals at h
  split at h
  · exact AOp.apply_fits h
  · split at h
    · revert h
      cases σ <;> intro h
      · exact ratApply_fits h
      · cases h
    · cases h

theorem BOp.apply_concat_fits {x y v : Val} (h : BOp.apply .concat x y = .ok v) : v.fits .str = true := by
  cases x <;> cases y <;> simp only [BOp.apply, Val.num?] at h
  all_goals first
    | (cases h; rfl)
    | cases h

theorem Val.str_of_fits {v : Val} (h : v.fits .str = true) : ∃ s, v = .str s := by
  cases v <;> simp_all [Val.fits]

theorem BOp.apply_bool_fits {op : BOp} (hop : ∀ o σ, op ≠ .arith o σ) (hc : op ≠ .concat) {x y v : Val}
    (h : BOp.apply op x y = .ok v) : v.fits .bool = true := by
  cases op
  · exact absurd rfl (hop _ _)
  case concat => exact absurd rfl hc
  all_goals
    cases x <;> cases y <;> simp only [BOp.apply] at h
    all_goals
      (try split at h)
      all_goals first
        | (cases h; rfl)
        | cases h

theorem at?_eq_ok {β : Type} {l : List β} {i : Nat} {x : β} (h : at? l i = .ok x) :
    ∃ hi : i < l.length, l[i] = x := by
  unfold at? at h
  split at h
  · rename_i y hy
    cases h
    obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp hy
    exact ⟨hi, hx⟩
  · cases h

theorem countIn_le {S : Sig} {snap : List MState} {name : String} :
    (g : List (Fin S.machines)) → {k : Nat} → countIn S snap name g = .ok k → k ≤ g.length
  | [], k, h => by simp only [countIn, Except.ok.injEq] at h; subst h; exact Nat.le_refl _
  | m :: g, k, h => by
    simp only [countIn] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i k' hk
          have := countIn_le g hk
          simp only [Except.ok.injEq] at h
          subst h
          simp only [List.length_cons]
          split <;> omega

theorem AggOp.apply_fits {op : AggOp} {vs : List Val} {v : Val} (h : op.apply vs = .ok v) :
    v.fits Ty.num = true := by
  unfold AggOp.apply at h
  split at h
  · rename_i ns _
    cases op <;> cases ns <;> simp only [AggOp.applyInt] at h <;>
      first | exact Val.check_fits h | cases h
  · generalize vs.filterMap Val.num? = ns at h
    cases op <;> cases ns <;> simp only [AggOp.applyRat] at h <;>
      first | exact Val.check_fits h | cases h

theorem oneIn_fits {S : Sig} {snap : List MState} (hs : S.Shaped snap) {τ : Ty} :
    (g : List ((m : Fin S.machines) × Option (Fin (S.vars m).length))) →
    g.all (fun p => match p.2 with
      | some v => (S.vars p.1).get v == τ
      | none => τ == .str) = true →
    {vs : List Val} → oneIn S snap g = .ok vs → ∀ v ∈ vs, v.fits τ = true
  | [], _, vs, h => by
    simp only [oneIn, Except.ok.injEq] at h; subst h; intro v hv; cases hv
  | p :: g, hg, vs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hg
    obtain ⟨x, hx, hxs⟩ := hs.get p.1
    have hl : p.1.val < snap.length := by rw [hs.1]; exact p.1.isLt
    have hxe : snap[p.1.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    have hw : ∀ w, oneAt S p.1 x p.2 = .ok w → w.fits τ = true := by
      intro w hw
      have hg1 := hg.1
      cases hp : p.2 with
      | some i =>
        rw [hp] at hw hg1
        simp only [beq_iff_eq] at hg1
        have hi : i.val < x.vars.length := by rw [hxs.2.1]; exact i.isLt
        simp only [oneAt, at?_of_lt hi, Except.ok.injEq] at hw
        subst hw
        have := hxs.2.2 i.val hi i.isLt
        rw [← List.get_eq_getElem (l := S.vars p.1) (i := i)] at this
        rw [← hg1]; exact this
      | none =>
        rw [hp] at hw hg1
        simp only [beq_iff_eq] at hg1
        subst hg1
        simp only [oneAt, at?_of_lt hxs.1, Except.ok.injEq] at hw
        subst hw; rfl
    simp only [oneIn, at?_of_lt hl, hxe] at h
    split at h
    · cases h
    · rename_i w hw'
      split at h
      · cases h
      · rename_i ws hws
        simp only [Except.ok.injEq] at h
        subst h
        intro v hv
        split at hv
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact hw _ hw'
          · exact oneIn_fits hs g hg.2 hws v hv
        · exact oneIn_fits hs g hg.2 hws v hv

theorem Ref.eval_fits {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me)
    {τ : Ty} {v : Val} : (r : Ref S me) → r.ty? = some τ → r.eval cx = .ok v → v.fits τ = true
  | .own i, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    obtain ⟨hi, hx⟩ := at?_eq_ok h
    subst hx
    rw [List.get_eq_getElem]
    exact hcx.2.1.2 i.val hi i.isLt
  | .other m i, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    split at h
    · rename_i x hx
      obtain ⟨hm, hxe⟩ := at?_eq_ok hx
      have hxs := hcx.1.2 m x (by rw [List.getElem?_eq_getElem hm, hxe])
      obtain ⟨hi, hv⟩ := at?_eq_ok h
      subst hv
      rw [List.get_eq_getElem]
      exact hxs.2.2 i.val hi i.isLt
    · cases h
  | .state m, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    repeat' split at h
    all_goals first
      | (cases h; rfl)
      | cases h
  | .field f σ, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    split at h
    · cases h
    · split at h
      · cases h; assumption
      · cases h
  | .time, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval, Except.ok.injEq] at h
    subst h
    simp only [Val.fits, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Int.natCast_nonneg _, hcx.2.2⟩
  | .count g name, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    split at h
    · rename_i k hk
      cases h
      have := countIn_le g hk
      simp only [Val.fits, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · cases h
  | .agg op g, hty, h => by
    simp only [Ref.ty?] at hty
    split at hty
    · cases hty
      simp only [Ref.eval] at h
      split at h
      · exact AggOp.apply_fits h
      · cases h
    · cases hty
  | .absent _, _, h => by simp [Ref.eval] at h
  | .res r q, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    split at h
    · exact Val.check_fits h
    · cases h
  | .one g σ, hty, h => by
    simp only [Ref.ty?] at hty
    split at hty
    · rename_i hg
      cases hty
      simp only [Ref.eval] at h
      split at h
      all_goals first
        | (cases h; done)
        | (rename_i w hw; cases h; exact oneIn_fits hcx.1 g hg hw _ (List.mem_singleton_self _))
    · cases hty
  | .uniq g, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    split at h <;> first | (cases h; rfl) | cases h
  | .key σ, hty, h => by
    simp only [Ref.ty?, Option.some.injEq] at hty
    subst hty
    simp only [Ref.eval] at h
    split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h

/-- **The static sort of an expression is sound for evaluation.** In a typed context, when
`Expr.ty?` gives an expression a sort, every value it evaluates to fits that sort: it is of that
sort, and an integer lies within the sort's range (an integer literal has the one-point range of its
value; an arithmetic node, the range of its arithmetic sort). -/
theorem Expr.eval_fits {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) :
    (x : Expr S me) → {τ : Ty} → {v : Val} → x.ty? = some τ → x.eval cx = .ok v → v.fits τ = true
  | .val w, τ, v, hty, h => by
    simp only [Expr.ty?] at hty
    split at hty
    · rename_i hfit
      simp only [Option.some.injEq] at hty
      simp only [Expr.eval, Except.ok.injEq] at h
      subst hty; subst h; exact hfit
    · cases hty
  | .ref r, τ, v, hty, h => Ref.eval_fits hcx r hty h
  | .un (.neg σ) a, τ, v, hty, h => by
    simp only [Expr.ty?] at hty
    split at hty
    · split at hty
      · cases hty
        simp only [Expr.eval] at h
        split at h
        · exact UOp.apply_neg_fits h
        · cases h
      · cases hty
    · cases hty
  | .un .not a, τ, v, hty, h => by
    simp only [Expr.ty?] at hty
    split at hty
    · cases hty
      simp only [Expr.eval] at h
      split at h
      · exact UOp.apply_not_fits h
      · cases h
    · cases hty
  | .bin op a b, τ, v, hty, h => by
    simp only [Expr.ty?] at hty
    split at hty
    · cases op <;> simp only [BOp.ty?] at hty <;> simp only [Expr.eval] at h
      · split at hty
        · cases hty
          split at h
          · exact BOp.apply_arith_fits h
          all_goals cases h
        · cases hty
      iterate 4
        (split at hty
         · cases hty
           split at h
           · exact BOp.apply_bool_fits (by intro o σ hc; cases hc) (by intro hc; cases hc) h
           all_goals cases h
         · cases hty)
      case concat =>
        split at hty
        · cases hty
          split at h
          · exact BOp.apply_concat_fits h
          all_goals cases h
        · cases hty
      all_goals
        split at hty
        · cases hty
          repeat' split at h
          all_goals first
            | (cases h; rfl)
            | cases h
        · cases hty
    · cases hty

end Exegra.Core.Behav
