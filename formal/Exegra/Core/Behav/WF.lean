import Exegra.Core.Behav.SortSound
import Exegra.Core.Behav.Time
import Exegra.Core.Behav.PendingPerm

/-! No step of a well-formed system fails with `sort`; phase 2 is a parallel step. -/

namespace Exegra.Core.Behav

/-! ### Well-formedness: no step of a well-formed system fails with `sort` -/

theorem mem_finList : (n : Nat) → (m : Fin n) → m ∈ finList n
  | n + 1, m => by
    simp only [finList_succ, List.mem_cons, List.mem_map]
    cases m using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j, mem_finList n j, rfl⟩

theorem shapedb_sound {S : Sig} {ms : List MState} (h : S.shapedb ms = true) : S.Shaped ms := by
  simp only [Sig.shapedb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun m x hx => ?_⟩
  have := h.2 m (mem_finList _ m)
  rw [hx] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, varsFitb_sound _ _ this.2⟩

theorem WF.shaped {sys : Sys} (h : sys.WF) : sys.init.Shaped sys := by
  replace h := WF.core h
  simp only [Sys.wfCore, Bool.and_eq_true] at h
  exact shapedb_sound h.1.1.1.1.1

theorem WF.timesOK {sys : Sys} (h : sys.WF) : sys.TimesOK := by
  replace h := WF.core h
  simp only [Sys.wfCore, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

theorem WF.sorted {sys : Sys} (h : sys.WF) : sys.init.Sorted := by
  replace h := WF.core h
  simp only [Sys.wfCore, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem Effect.wt_withAfter {S : Sig} {me : Fin S.machines} (a : Nat) (e : Effect S me) :
    (e.withAfter a).wt = e.wt := by
  cases e with
  | set v rhs =>
    cases rhs with
    | val w =>
      cases w with
      | int n =>
        simp only [Effect.withAfter, Effect.wt, Expr.ty?, Val.ty, Val.fits]
        simp only [Int.le_refl, decide_true, Bool.and_self, ite_true]
        cases (S.vars me).get v <;> rfl
      | _ => rfl
    | _ => rfl
  | send ev l f r sz chk pl =>
    cases sz with
    | none => rfl
    | some x =>
      cases x with
      | val w =>
        cases w with
        | int n => cases chk <;> simp [Effect.withAfter, Effect.wt, Expr.ty?, Val.fits, Val.ty]
        | _ => rfl
      | _ => rfl
  | timer n d ev pl => cases d <;> rfl
  | _ => rfl

theorem mapIdx_all {α β : Type} (f : Nat → α → β) (p : β → Bool) (q : α → Bool)
    (h : ∀ i x, p (f i x) = q x) (l : List α) : (l.mapIdx f).all p = l.all q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_mapIdx]
  constructor
  · intro H x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have := H _ ⟨i, hi, rfl⟩
    rwa [h] at this
  · rintro H b ⟨i, hi, rfl⟩
    rw [h]
    exact H _ (List.getElem_mem hi)

/-- Substituting draws keeps a system well-formed: it changes only the delays of effects. -/
theorem resolve_wf {sys : Sys} (h : sys.WF) (ds : List Nat) : (sys.resolve ds).WF := by
  have key : (sys.resolve ds).wfCore = sys.wfCore := by
    unfold Sys.wfCore
    simp only [resolve_sig, resolve_init]
    congr 1
    congr 1
    funext m
    simp only [Sys.resolve]
    apply mapIdx_all
    intro i t
    simp only [Trans.wt]
    congr 1
    apply mapIdx_all
    intro j eff
    cases sys.siteDraw ds m.val i j with
    | none => rfl
    | some a => exact Effect.wt_withAfter a eff
  have hd : (sys.resolve ds).dists = sys.dists := rfl
  have h1 := WF.core h
  have h2 := WF.dists h
  unfold Sys.WF Sys.wf
  rw [key, h1, hd]
  simpa [List.all_eq_true] using h2

/-- **The executable delivery is proved against the relation** (`deliver_eq_step`, for a
well-formed system). -/
theorem deliver_iff_step {sys : Sys} (_hwf : sys.WF) {mask : List Bool} {c : Cfg} {l : Label}
    {t : State} :
    (deliver sys mask c l).map (outcome mask c) = some t ↔ Step sys mask c l t :=
  deliver_eq_step

/-- **The queue is sorted in every reachable state** of a well-formed system. -/
theorem sorted_invariant (sys : Sys) (h : sys.WF) :
    (Sys.lts sys).Invariant (fun s => s.cfg.Sorted) :=
  sorted_invariant_of_init sys (WF.sorted h)

theorem WF.trans {sys : Sys} (h : sys.WF) (m : Fin sys.sig.machines) :
    ∀ t ∈ sys.trans m, t.wt = true := by
  replace h := WF.core h
  simp only [Sys.wfCore, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 m (mem_finList _ m)

/-! #### Well-typed expressions do not fail with `sort` -/

theorem Val.num_of_fits {v : Val} {τ : Ty} (h : v.fits τ = true) (hi : τ.isInt = true) :
    ∃ q, v.num? = some q := by
  cases v <;> cases τ <;> simp_all [Val.fits, Ty.isInt, Val.num?]

theorem Val.bool_of_fits {v : Val} (h : v.fits .bool = true) : ∃ b, v = .bool b := by
  cases v <;> simp_all [Val.fits]

theorem Val.sameSort_of_fits {v w : Val} {τ υ : Ty} (hv : v.fits τ = true) (hw : w.fits υ = true)
    (hc : τ.comparable υ = true) : Val.sameSort v w.ty = true := by
  cases v <;> cases w <;> cases τ <;> cases υ <;> simp_all [Val.fits, Ty.comparable, Val.sameSort, Val.ty]

theorem checked_ne_sort (τ : ATy) (a b r : Int) : checked τ a b r ≠ .error .sort := by
  unfold checked
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · split <;> intro h <;> cases h

theorem AOp.apply_ne_sort (op : AOp) (τ : ATy) (a b : Int) : op.apply τ a b ≠ .error .sort := by
  cases op <;> simp only [AOp.apply]
  all_goals
    repeat' split
    all_goals first
      | exact checked_ne_sort _ _ _ _
      | exact ratChecked_ne (by decide) (by decide)
      | (intro h; cases h)

/-- Arithmetic on two numbers does not fail with `sort`. -/
theorem BOp.apply_arith_ne_sort {op : AOp} {τ : ATy} {x y : Val} {a b : Rat} (hx : x.num? = some a)
    (hy : y.num? = some b) : BOp.apply (.arith op τ) x y ≠ .error .sort := by
  simp only [BOp.apply]
  unfold arithVals
  split
  · exact AOp.apply_ne_sort _ _ _ _
  · rw [hx, hy]
    cases τ
    · exact ratApply_ne (by decide) (by decide) (by decide)
    · intro h; cases h

/-- A string joined with a string or a number of a numeric sort is never a sort error. -/
theorem BOp.apply_concat_ne_sort {x y : Val} {a b : Ty}
    (hc : ((a == .str && (b == .str || b.isInt)) || (a.isInt && b == .str)) = true)
    (hx : x.fits a = true) (hy : y.fits b = true) : BOp.apply .concat x y ≠ .error .sort := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨rfl, hb⟩ | ⟨ha, rfl⟩
  · obtain ⟨s, rfl⟩ := Val.str_of_fits hx
    rcases hb with rfl | hb
    · obtain ⟨t, rfl⟩ := Val.str_of_fits hy
      simp [BOp.apply]
    · obtain ⟨q, hq⟩ := Val.num_of_fits hy hb
      cases y <;> simp_all [BOp.apply, Val.num?]
  · obtain ⟨t, rfl⟩ := Val.str_of_fits hy
    obtain ⟨q, hq⟩ := Val.num_of_fits hx ha
    cases x <;> simp_all [BOp.apply, Val.num?]

theorem BOp.apply_lt_ne_sort {x y : Val} {a b : Rat} (hx : x.num? = some a) (hy : y.num? = some b) :
    BOp.apply .lt x y ≠ .error .sort := by
  cases x <;> cases y <;> simp_all [BOp.apply, Val.num?]

theorem BOp.apply_le_ne_sort {x y : Val} {a b : Rat} (hx : x.num? = some a) (hy : y.num? = some b) :
    BOp.apply .le x y ≠ .error .sort := by
  cases x <;> cases y <;> simp_all [BOp.apply, Val.num?]

theorem UOp.apply_neg_ne_sort {σ : ATy} {v : Val} {q : Rat} (hv : v.num? = some q) :
    UOp.apply (.neg σ) v ≠ .error .sort := by
  cases v <;> simp only [Val.num?, reduceCtorEq] at hv
  · simp only [UOp.apply]; exact checked_ne_sort _ _ _ _
  · cases σ <;> simp only [UOp.apply]
    · exact ratChecked_ne (by decide) (by decide)
    · intro h; cases h

theorem Val.check_ofRat_ne_sort (q : Rat) : Val.check Ty.num (Val.ofRat q) ≠ .error .sort := by
  unfold Val.ofRat
  split <;> (simp only [Val.check, Val.sameSort]; split <;> intro h <;> cases h)

theorem Val.check_num_int_ne_sort (n : Int) : Val.check Ty.num (.int n) ≠ .error .sort := by
  simp only [Val.check, Val.sameSort]; split <;> intro h <;> cases h

theorem allInts_length : (vs : List Val) → {ns : List Int} → allInts vs = some ns → ns.length = vs.length
  | [], ns, h => by simp only [allInts, Option.some.injEq] at h; subst h; rfl
  | .int n :: vs, ns, h => by
    simp only [allInts] at h
    cases h' : allInts vs with
    | none => rw [h'] at h; cases h
    | some ms => rw [h'] at h; cases h; simp [allInts_length vs h']
  | .bool _ :: _, _, h | .str _ :: _, _, h | .lit _ _ :: _, _, h | .rat _ :: _, _, h => by cases h

theorem filterMap_num_length : (vs : List Val) → (∀ v ∈ vs, v.num?.isSome = true) →
    (vs.filterMap Val.num?).length = vs.length
  | [], _ => rfl
  | v :: vs, h => by
    have hv := h v List.mem_cons_self
    have ih := filterMap_num_length vs (fun w hw => h w (List.mem_cons_of_mem _ hw))
    cases hq : v.num? with
    | none => rw [hq] at hv; cases hv
    | some q => simp [List.filterMap_cons, hq, ih]

/-- An aggregate of numbers does not fail with `sort` when it is a sum or has a value. -/
theorem AggOp.apply_ne_sort (op : AggOp) (vs : List Val) (hne : op = .sum ∨ vs ≠ [])
    (hnum : ∀ v ∈ vs, v.num?.isSome = true) : op.apply vs ≠ .error .sort := by
  unfold AggOp.apply
  split
  · rename_i ns hns
    have hl := allInts_length vs hns
    cases op <;> cases ns <;> simp only [AggOp.applyInt] <;>
      first
        | exact Val.check_num_int_ne_sort _
        | (exfalso; rcases hne with h | h
           · cases h
           · apply h; exact List.length_eq_zero_iff.mp (by simpa using hl.symm))
  · have hl := filterMap_num_length vs hnum
    generalize vs.filterMap Val.num? = ns at hl
    cases op <;> cases ns <;> simp only [AggOp.applyRat] <;>
      first
        | exact Val.check_ofRat_ne_sort _
        | (exfalso; rcases hne with h | h
           · cases h
           · apply h; exact List.length_eq_zero_iff.mp (by simpa using hl.symm))

theorem at?_ne_sort {β : Type} {l : List β} {i : Nat} (h : at? l i = .error .sort) : False := by
  unfold at? at h; split at h <;> cases h

theorem countIn_ne_sort {S : Sig} {snap : List MState} {name : String} :
    (g : List (Fin S.machines)) → countIn S snap name g ≠ .error .sort
  | [] => by simp [countIn]
  | m :: g => by
    simp only [countIn]
    cases h1 : at? snap m.val with
    | error e => intro h; injection h with h; subst h; exact at?_ne_sort h1
    | ok x =>
      simp only []
      cases h2 : at? (S.states m) x.ctrl with
      | error e => intro h; injection h with h; subst h; exact at?_ne_sort h2
      | ok nm =>
        simp only []
        cases h3 : countIn S snap name g with
        | error e => intro h; injection h with h; subst h; exact countIn_ne_sort g h3
        | ok k => intro h; cases h

theorem oneIn_ne_sort {S : Sig} {snap : List MState} :
    (g : List ((m : Fin S.machines) × Option (Fin (S.vars m).length))) → oneIn S snap g ≠ .error .sort
  | [] => by simp [oneIn]
  | p :: g => by
    simp only [oneIn]
    cases h1 : at? snap p.1.val with
    | error e => intro h; injection h with h; subst h; exact at?_ne_sort h1
    | ok x =>
      simp only []
      have h2 : oneAt S p.1 x p.2 ≠ .error .sort := by
        unfold oneAt; split
        · intro h; exact at?_ne_sort h
        · split
          · intro h; cases h
          · rename_i e he; intro h; injection h with h; subst h; exact at?_ne_sort he
      cases h3 : oneAt S p.1 x p.2 with
      | error e => intro h; injection h with h; subst h; exact h2 h3
      | ok v =>
        simp only []
        cases h4 : oneIn S snap g with
        | error e => intro h; injection h with h; subst h; exact oneIn_ne_sort g h4
        | ok vs => intro h; cases h

theorem intsIn_ok {S : Sig} {snap : List MState} (hs : S.Shaped snap) :
    (g : List ((m : Fin S.machines) × Fin (S.vars m).length)) →
    g.all (fun p => ((S.vars p.1).get p.2).isInt) = true →
      ∃ ns, intsIn snap g = .ok ns ∧ ns.length ≤ g.length ∧ ∀ v ∈ ns, v.num?.isSome = true
  | [], _ => ⟨[], rfl, Nat.le_refl _, fun _ h => by cases h⟩
  | p :: g, hg => by
    simp only [List.all_cons, Bool.and_eq_true] at hg
    obtain ⟨x, hx, hxs⟩ := hs.get p.1
    have hl : p.1.val < snap.length := by rw [hs.1]; exact p.1.isLt
    have hxe : snap[p.1.val] = x := by
      rw [List.getElem?_eq_getElem hl] at hx; exact Option.some.inj hx
    have hv : p.2.val < x.vars.length := by rw [hxs.2.1]; exact p.2.isLt
    have hfit := hxs.2.2 p.2.val hv p.2.isLt
    rw [← List.get_eq_getElem (l := S.vars p.1) (i := p.2)] at hfit
    obtain ⟨n, hn⟩ := Val.num_of_fits hfit hg.1
    obtain ⟨ns, hns, hlen, hnum⟩ := intsIn_ok hs g hg.2
    refine ⟨if x.live then x.vars[p.2.val] :: ns else ns, ?_, ?_, ?_⟩
    · simp only [intsIn, at?_of_lt hl, hxe, at?_of_lt hv, hn, hns]
    · split <;> simp <;> omega
    · intro v hv'
      split at hv'
      · rcases List.mem_cons.mp hv' with rfl | hv'
        · rw [hn]; rfl
        · exact hnum v hv'
      · exact hnum v hv'

theorem Val.check_int_ne_sort (lo hi n : Int) : Val.check (.int lo hi) (.int n) ≠ .error .sort := by
  simp only [Val.check, Val.sameSort]; split <;> intro h <;> cases h

theorem Ref.eval_ne_sort {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) :
    (r : Ref S me) → {τ : Ty} → r.ty? = some τ → r.eval cx ≠ .error .sort
  | .count g name, _, _ => by
    simp only [Ref.eval]
    cases h : countIn S cx.snap name g with
    | ok k => intro h'; cases h'
    | error e => simp only []; intro h'; injection h' with h'; subst h'; exact countIn_ne_sort g h
  | .agg op g, _, hty => by
    simp only [Ref.ty?] at hty
    split at hty
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hc
      obtain ⟨ns, hns, _, hnum⟩ := intsIn_ok hcx.1 g hc.1
      simp only [Ref.eval, hns]
      by_cases h0 : op = .sum ∨ ns ≠ []
      · exact AggOp.apply_ne_sort op ns h0 hnum
      · simp only [not_or, ne_eq, Decidable.not_not] at h0
        obtain ⟨hop, rfl⟩ := h0
        cases op with
        | sum => exact absurd rfl hop
        | min => simp [AggOp.apply, allInts, AggOp.applyInt]
        | max => simp [AggOp.apply, allInts, AggOp.applyInt]
    · cases hty
  | .own v, _, _ => by
    simp only [Ref.eval, at?]; split <;> intro h <;> cases h
  | .other m v, _, _ => by
    simp only [Ref.eval]
    cases h1 : at? cx.snap m.val with
    | error e => intro h; injection h with h; subst h; exact at?_ne_sort h1
    | ok ms => simp only []; intro h; exact at?_ne_sort h
  | .state m, _, _ => by
    simp only [Ref.eval]
    cases h1 : at? cx.snap m.val with
    | error e => intro h; injection h with h; subst h; exact at?_ne_sort h1
    | ok ms =>
      simp only []
      cases h2 : at? (S.states m) ms.ctrl with
      | error e => intro h; injection h with h; subst h; exact at?_ne_sort h2
      | ok nm => intro h; cases h
  | .field f τ, _, _ => by
    simp only [Ref.eval]
    repeat' split
    all_goals intro h; cases h
  | .time, _, _ => by simp [Ref.eval]
  | .absent _, _, _ => by simp [Ref.eval]
  | .res r q, _, _ => by
    simp only [Ref.eval]
    split
    · simp only [Val.check, Val.sameSort]; split <;> intro h <;> cases h
    · intro h; cases h
  | .one g _, _, _ => by
    simp only [Ref.eval]
    split
    all_goals first
      | (intro h; cases h; done)
      | (rename_i e he; intro h; injection h with h; subst h; exact oneIn_ne_sort g he)
  | .uniq g, _, _ => by
    simp only [Ref.eval]
    split
    all_goals first
      | (intro h; cases h; done)
      | (rename_i e he; intro h; injection h with h; subst h; exact oneIn_ne_sort g he)
  | .key _, _, _ => by
    simp only [Ref.eval]
    repeat' split
    all_goals intro h; cases h

theorem ne_sort_of {α β : Type} {x : Except Err α} {err : Err} (hx : x ≠ .error .sort)
    (h : x = .error err) : (Except.error err : Except Err β) ≠ .error .sort := by
  intro h'; injection h' with h'; subst h'; exact hx h

/-- **A well-typed expression does not fail with `sort`** in a typed context. -/
theorem Expr.eval_ne_sort {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) :
    (x : Expr S me) → {τ : Ty} → x.ty? = some τ → x.eval cx ≠ .error .sort
  | .val w, τ, hty => by simp [Expr.eval]
  | .ref r, τ, hty => by simp only [Expr.eval]; exact Ref.eval_ne_sort hcx r hty
  | .un (.neg σ) a, τ, hty => by
    simp only [Expr.ty?] at hty
    split at hty
    · rename_i υ hυ
      split at hty
      · rename_i hi
        simp only [Expr.eval]
        split
        · rename_i v hv
          obtain ⟨n, hn⟩ := Val.num_of_fits (Expr.eval_fits hcx a hυ hv) hi
          exact UOp.apply_neg_ne_sort hn
        · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx a hυ) hr
      · cases hty
    · cases hty
  | .un .not a, τ, hty => by
    simp only [Expr.ty?] at hty
    split at hty
    · rename_i hυ
      simp only [Expr.eval]
      split
      · rename_i v hv
        obtain ⟨b, rfl⟩ := Val.bool_of_fits (Expr.eval_fits hcx a hυ hv)
        intro h; cases h
      · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx a hυ) hr
    · cases hty
  | .bin op a b, τ, hty => by
    simp only [Expr.ty?] at hty
    split at hty
    · rename_i τa τb ha hb
      have iha := Expr.eval_ne_sort hcx a ha
      have ihb := Expr.eval_ne_sort hcx b hb
      have fa := fun {v} (hv : a.eval cx = .ok v) => Expr.eval_fits hcx a ha hv
      have fb := fun {v} (hv : b.eval cx = .ok v) => Expr.eval_fits hcx b hb hv
      cases op <;> simp only [BOp.ty?] at hty <;> simp only [Expr.eval]
      -- arithmetic, comparisons: both operands integers, or of comparable sorts
      iterate 5
        (split at hty
         · rename_i hc
           split
           · rename_i x y hx hy
             first
               | (simp only [Bool.and_eq_true] at hc
                  obtain ⟨n, hn⟩ := Val.num_of_fits (fa hx) hc.1
                  obtain ⟨m, hm⟩ := Val.num_of_fits (fb hy) hc.2
                  first
                    | exact BOp.apply_arith_ne_sort hn hm
                    | exact BOp.apply_lt_ne_sort hn hm
                    | exact BOp.apply_le_ne_sort hn hm)
               | (have hs := Val.sameSort_of_fits (fa hx) (fb hy) hc
                  simp only [BOp.apply, hs, ↓reduceIte]
                  intro h; cases h)
           all_goals (intro h; injection h with h; subst h; first | exact iha ‹_› | exact ihb ‹_›)
         · cases hty)
      case concat =>
        split at hty
        · rename_i hc
          split
          · rename_i x y hx hy
            exact BOp.apply_concat_ne_sort hc (fa hx) (fb hy)
          all_goals (intro h; injection h with h; subst h; first | exact iha ‹_› | exact ihb ‹_›)
        · cases hty
      -- `and`, `or`, `imp`: both operands Booleans
      all_goals
        split at hty
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          repeat' split
          all_goals first
            | (intro h; injection h with h; subst h; first | exact iha ‹_› | exact ihb ‹_›)
            | (intro h; cases h; rename_i hne hv; obtain ⟨q, rfl⟩ := Val.bool_of_fits (fb hv); exact hne q rfl)
            | (intro h; cases h; rename_i hf ht hv; obtain ⟨q, rfl⟩ := Val.bool_of_fits (fa hv); cases q <;> simp_all)
            | (intro h; cases h)
        · cases hty
    · cases hty


/-! #### Well-formed systems do not fail with `sort` -/

theorem Val.check_ne_sort {τ υ : Ty} {v : Val} (hv : v.fits υ = true) (hc : υ.comparable τ = true) :
    Val.check τ v ≠ .error .sort := by
  unfold Val.check
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · rename_i hs
      exfalso; apply hs
      cases v <;> cases τ <;> cases υ <;> simp_all [Val.fits, Ty.comparable, Val.sameSort]

theorem evalPayload_ne_sort {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) :
    (pl : List (Nat × Expr S me)) → pl.all (fun p => p.2.ty?.isSome) = true →
    evalPayload cx pl ≠ .error .sort
  | [], _ => by simp [evalPayload]
  | (f, x) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨τ, hτ⟩, hrest⟩ := h
    simp only [evalPayload]
    split
    · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx x hτ) hr
    · split
      · rename_i err hr; exact ne_sort_of (evalPayload_ne_sort hcx rest hrest) hr
      · intro h; cases h

theorem sizeOfE_ne_sort {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) (ev : Nat)
    (chk : Bool) : (sz : Option (Expr S me)) → sz.all (fun x => x.ty?.isSome) = true →
    sizeOfE cx ev chk sz ≠ .error .sort
  | none, _ => by simp [sizeOfE]
  | some x, h => by
    simp only [Option.all_some, Option.isSome_iff_exists] at h
    obtain ⟨τ, hτ⟩ := h
    simp only [sizeOfE]
    split
    · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx x hτ) hr
    · intro h; cases sizeOfVal_err (n := 0) h

theorem unitsOfE_ne_sort {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) (res units : Nat) :
    (ux : Option (Expr S me)) → ux.all (fun x => x.ty?.isSome) = true →
    unitsOfE cx res units ux ≠ .error .sort
  | none, _ => by simp [unitsOfE]
  | some x, h => by
    simp only [Option.all_some, Option.isSome_iff_exists] at h
    obtain ⟨τ, hτ⟩ := h
    simp only [unitsOfE]
    split
    · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx x hτ) hr
    · intro h; cases unitsOfVal_err h

theorem Delay.eval_ne_sort {S : Sig} {me : Fin S.machines} {cx : Ctx} (hcx : cx.Typed S me) (name : Nat) :
    (d : Delay S me) → d.wt = true → d.eval cx name ≠ .error .sort
  | .fixed _, _ => by simp [Delay.eval]
  | .expr x _, h => by
    simp only [Delay.wt, Option.isSome_iff_exists] at h
    obtain ⟨τ, hτ⟩ := h
    simp only [Delay.eval]
    split
    · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx x hτ) hr
    · intro h; rcases delayVal_err h with h | h <;> cases h

theorem maxSafe_of_lt {t : Nat} (h : t < timeLimit) : (t : Int) ≤ maxSafe := by
  simp only [timeLimit] at h; simp only [maxSafe]; omega

theorem runEffects_ne_sort {S : Sig} {me : Fin S.machines} {c : Cfg} {e : Entry}
    (hsnap : S.Shaped c.machines) (ht : (c.time : Int) ≤ maxSafe) :
    (effs : List (Effect S me)) → (∀ f ∈ effs, f.wt = true) → (own : MState) →
    VarsFit (S.vars me) own.vars → runEffects c e effs own ≠ .error .sort
  | [], _, own, _ => by simp [runEffects]
  | .set v rhs :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt] at hwt
    split at hwt
    · rename_i υ hυ
      have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
      simp only [runEffects]
      split
      · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx rhs hυ) hr
      · rename_i x hx
        split
        · rename_i err hr
          exact ne_sort_of (Val.check_ne_sort (Expr.eval_fits hcx rhs hυ hx) hwt) hr
        · rename_i x' hx'
          split
          · have hfx := Val.check_fits hx'
            rw [List.get_eq_getElem] at hfx
            exact runEffects_ne_sort hsnap ht rest hrest _ (hf.set v.isLt hfx)
          · intro h; cases h
    · cases hwt
  | .emit ev after pl :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt] at hwt
    have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
    simp only [runEffects]
    split
    · intro h; cases h
    · split
      · rename_i err hr; exact ne_sort_of (evalPayload_ne_sort hcx pl hwt) hr
      · split
        · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
        · intro h; cases h
  | .timer n after ev pl :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt, Bool.and_eq_true] at hwt
    have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_sort_of (Delay.eval_ne_sort hcx n after hwt.1) hr
    split
    · intro h; cases h
    · split
      · rename_i err hr; exact ne_sort_of (evalPayload_ne_sort hcx pl hwt.2) hr
      · split
        · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
        · intro h; cases h
  | .cancel n :: rest, hw, own, hf => by
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
    · intro h; cases h
  | .reply ev after pl :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt] at hwt
    have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
    simp only [runEffects]
    split
    · intro h; cases h
    · split
      · rename_i err hr; exact ne_sort_of (evalPayload_ne_sort hcx pl hwt) hr
      · split
        · intro h; cases h
        · split
          · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
          · intro h; cases h
  | .request res _ units ux _ _ _ _ _ pl :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt, Bool.and_eq_true] at hwt
    have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_sort_of (unitsOfE_ne_sort hcx res units ux hwt.1) hr
    · split
      · rename_i err hr; exact ne_sort_of (evalPayload_ne_sort hcx pl hwt.2) hr
      · split
        · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
        · intro h; cases h
  | .release res _ units ux :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt] at hwt
    have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_sort_of (unitsOfE_ne_sort hcx res units ux hwt) hr
    · split
      · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
      · intro h; cases h
  | .send ev _ _ _ sz chk pl :: rest, hw, own, hf => by
    have hwt := hw _ List.mem_cons_self
    have hrest := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [Effect.wt, Bool.and_eq_true] at hwt
    have hcx : (ctxOf c e own).Typed S me := ⟨hsnap, hf, ht⟩
    simp only [runEffects]
    split
    · rename_i err hr; exact ne_sort_of (sizeOfE_ne_sort hcx ev chk sz hwt.1) hr
    · split
      · rename_i err hr; exact ne_sort_of (evalPayload_ne_sort hcx pl hwt.2) hr
      · split
        · rename_i err hr; intro h; injection h with h; subst h; cases replyTo_err hr
        · split
          · rename_i err hr; exact ne_sort_of (runEffects_ne_sort hsnap ht rest hrest own hf) hr
          · intro h; cases h

/-- Every transition of the system is well-typed. -/
def Sys.TransWT (sys : Sys) : Prop := ∀ m, ∀ t ∈ sys.trans m, Trans.wt t = true

theorem phase2_ne_sort {sys : Sys} {c : Cfg} {e : Entry} (hwt : sys.TransWT)
    (hsnap : sys.sig.Shaped c.machines) (ht : (c.time : Int) ≤ maxSafe) :
    (ws : List (Winner sys)) → (ms : List MState) → sys.sig.Shaped ms →
    phase2 sys c e ws ms ≠ .error .sort
  | [], ms, _ => by simp [phase2]
  | w :: ws, ms, hs => by
    obtain ⟨own, ho, hown⟩ := hs.get w.mach
    have htw := hwt w.mach _ (List.get_mem _ w.idx)
    simp only [Trans.wt, Bool.and_eq_true, List.all_eq_true] at htw
    simp only [phase2, ho]
    split
    · rename_i err hr
      refine ne_sort_of ?_ hr
      simp only [fireOne]
      split
      · rename_i err' hr'; exact ne_sort_of (runEffects_ne_sort hsnap ht _ htw.2 own hown.2) hr'
      · intro h; cases h
    · rename_i st out hf
      split
      · rename_i err hr
        exact ne_sort_of (phase2_ne_sort hwt hsnap ht ws _ (hs.set (fireOne_shaped (r := (st, out)) hown hf))) hr
      · intro h; cases h

theorem scan_ne_sort {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    {m : Fin sys.sig.machines} {own : MState} (hwt : sys.TransWT)
    (hcx : (ctxOf c e own).Typed sys.sig m) :
    (is : List (Fin (sys.trans m).length)) → scan sys act c e m own is ≠ .error .sort
  | [] => by simp [scan]
  | i :: is => by
    have ih := scan_ne_sort (act := act) hwt hcx is
    have htw := hwt m _ (List.get_mem _ i)
    simp only [Trans.wt, Bool.and_eq_true, beq_iff_eq] at htw
    simp only [scan]
    split
    · split
      · exact ih
      · split
        · split
          · exact ih
          · intro h; cases h
        · exact ih
        · rename_i v hne₁ hne₂ hv
          exfalso
          obtain ⟨b, rfl⟩ := Val.bool_of_fits (Expr.eval_fits hcx _ htw.1 hv)
          cases b
          · exact hne₂ rfl
          · exact hne₁ rfl
        · rename_i err hr; exact ne_sort_of (Expr.eval_ne_sort hcx _ htw.1) hr
    · exact ih

theorem winnersOf_ne_sort {sys : Sys} {act : List (Nat × Fault)} {c : Cfg} {e : Entry}
    (hwt : sys.TransWT) (hsnap : sys.sig.Shaped c.machines) (ht : (c.time : Int) ≤ maxSafe) :
    (ms : List (Fin sys.sig.machines)) → winnersOf sys act c e ms ≠ .error .sort
  | [] => by simp [winnersOf]
  | m :: ms => by
    obtain ⟨own, ho, hown⟩ := hsnap.get m
    have hl : m.val < c.machines.length := by rw [hsnap.1]; exact m.isLt
    have hoe : c.machines[m.val] = own := by
      rw [List.getElem?_eq_getElem hl] at ho; exact Option.some.inj ho
    have hcx : (ctxOf c e own).Typed sys.sig m := ⟨hsnap, hown.2, ht⟩
    simp only [winnersOf, choose, at?_of_lt hl, hoe]
    split
    · rename_i err hr
      split at hr
      · rename_i err' hr'; cases hr; exact ne_sort_of (scan_ne_sort hwt hcx _) hr'
      · cases hr
      · cases hr
    · split
      · rename_i err hr; exact ne_sort_of (winnersOf_ne_sort hwt hsnap ht ms) hr
      · intro h; cases h

theorem WF.transWT {sys : Sys} (h : sys.WF) : sys.TransWT := fun m => WF.trans h m

/-- **No step of a well-formed system fails with `sort`** from a shaped configuration whose
times are in order and below `2^53`. -/
theorem deliver_ne_sort {sys : Sys} (hwf : sys.WF) {mask : List Bool} {c : Cfg} (hs : c.Shaped sys)
    (ht : c.TimeOK) (k : Nat) (wds : List Nat) : deliverAt sys mask c k wds ≠ some (.error .sort) := by
  intro h
  obtain ⟨e, he, _, hf⟩ := deliver_error_form h
  have hel : e.time < timeLimit := (ht.2 e (List.mem_of_getElem? he)).2
  rcases hf with hf | ⟨_, hr | hr⟩ | ⟨c1, e1, hfr, he1, ⟨act, hw⟩ | ⟨ws, hp⟩⟩
  · exact hf.ne_sort rfl
  · cases hr
  · cases hr
  · have hte : ((c1.popP (sys.active mask) sys.sig.machines k e1).time : Int) ≤ maxSafe := by
      have : (c1.popP (sys.active mask) sys.sig.machines k e1).time = e.time := by rw [he1]; rfl
      rw [this]; exact maxSafe_of_lt hel
    rw [winners_eq] at hw
    exact winnersOf_ne_sort (c := c1.popP (sys.active mask) sys.sig.machines k e1) (WF.transWT hwf) (hfr.shaped hs) hte _ hw
  · have hte : ((c1.popP (sys.active mask) sys.sig.machines k e1).time : Int) ≤ maxSafe := by
      have : (c1.popP (sys.active mask) sys.sig.machines k e1).time = e.time := by rw [he1]; rfl
      rw [this]; exact maxSafe_of_lt hel
    exact phase2_ne_sort (c := c1.popP (sys.active mask) sys.sig.machines k e1) (WF.transWT hwf) (hfr.shaped hs) hte ws c1.machines (hfr.shaped hs) hp

/-- **`sort` is unreachable in a well-formed system**: no step from a reachable configuration fails
with `sort`. -/
theorem sort_unreachable (sys : Sys) (hwf : sys.WF) {m : List Bool} {c : Cfg}
    (hr : (Sys.lts sys).Reach (.run m c)) (l : Label) : deliver sys m c l ≠ some (.error .sort) := by
  intro hd
  unfold deliver at hd
  split at hd
  · split at hd
    · cases hd
    · exact deliver_ne_sort (sys := sys.resolve l.draws) (resolve_wf hwf l.draws)
        (shaped_invariant sys (WF.shaped hwf) _ hr) (time_invariant sys (WF.timesOK hwf) _ hr) _ _ hd
  · cases hd

/-- **A well-formed system reaches no state of the wrong shape**, with no bound on runs. -/
theorem wf_shaped_invariant (sys : Sys) (hwf : sys.WF) :
    (Sys.lts sys).Invariant (fun s => s.Shaped sys) :=
  shaped_invariant sys (WF.shaped hwf)

theorem mapM_congr_opt {α β : Type} (f g : α → Option β) : ∀ l : List α, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons]
    rw [h x List.mem_cons_self, mapM_congr_opt f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem phase2_eq_par_from {sys : Sys} {c : Cfg} {e : Entry} :
    (ws : List (Winner sys)) → (ms : List MState) → (ws.map (·.mach)).Nodup →
    machinesAfter (phase2 sys c e ws ms) =
      (ws.mapM (parUpd sys c e ms)).map (fun upd => upd.foldl (fun ms p => ms.set p.1 p.2) ms)
  | [], ms, _ => by simp [phase2, machinesAfter, Except.toOption]
  | w :: ws, ms, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    cases hms : ms[w.mach.val]? with
    | none => simp [phase2, machinesAfter, Except.toOption, parUpd, hms]
    | some own =>
      cases hf : fireOne sys c e w own with
      | error err => simp [phase2, machinesAfter, Except.toOption, parUpd, hms, hf]
      | ok r =>
        obtain ⟨st, out⟩ := r
        rw [machinesAfter_cons_ok hms hf, phase2_eq_par_from ws (ms.set w.mach.val st) hnd'.2]
        have hcongr : ws.mapM (parUpd sys c e (ms.set w.mach.val st)) = ws.mapM (parUpd sys c e ms) := by
          apply mapM_congr_opt
          intro x hx
          have hne : x.mach.val ≠ w.mach.val := by
            intro h
            apply hnd'.1
            exact List.mem_map.mpr ⟨x, hx, Fin.ext h⟩
          simp only [parUpd, List.getElem?_set_ne (Ne.symm hne)]
        rw [hcongr]
        simp only [List.mapM_cons, parUpd, hms, hf, Option.bind_some, Except.toOption, Option.map_some]
        cases ws.mapM (parUpd sys c e ms) <;> simp

/-- **Phase 2 is a parallel step** (review-M2.1, finding 5): when the winners are on distinct
machines, the machines after phase 2 are the starting machines with every winner's result written
at its machine, each winner having fired from the starting machine and the snapshot, in no
particular order. -/
theorem phase2_eq_par {sys : Sys} {c : Cfg} {e : Entry} {ws : List (Winner sys)}
    (h : (ws.map (·.mach)).Nodup) :
    machinesAfter (phase2 sys c e ws c.machines) =
      (ws.mapM (fun w => (c.machines[w.mach.val]?).bind fun o =>
          ((fireOne sys c e w o).toOption).map (fun r => (w.mach.val, r.1)))).map
        (fun upd => upd.foldl (fun ms p => ms.set p.1 p.2) c.machines) :=
  phase2_eq_par_from ws c.machines h

end Exegra.Core.Behav
