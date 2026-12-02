import Exegra.Fn.Eval

/-!
Laws of the business-language core that backends and reviewers may rely on
(docs/business-language.md, 4.9).

* **Map fusion.** `map f (map g xs)` is `map (g then f) xs` when `g` cannot fail
  (`mapM_fusion`, and for terms `eval_map_map`). The side condition is needed: with a `g` that
  can fail the two report different errors, since the fused form applies `f` to the first item
  before `g` sees the second (`mapM_fusion_needs_total`). Errors are values with an order, so a
  backend may fuse only where the law holds.
* **JSON round trip for scalars.** Reading back the JSON of a string, a Boolean, a number or an
  integer in range gives the value (`fromJ_toJ_str`, `_bool`, `_num`, `_int`).
-/

namespace Exegra.Fn

variable {D : List Ty} {S : List Sig}

/-! ### Map fusion -/

theorem mapM_total {ε α β : Type} (g : α → Except ε β) (hg : ∀ x, ∃ y, g x = .ok y) :
    ∀ xs : List α, ∃ ys, xs.mapM g = .ok ys
  | [] => ⟨[], rfl⟩
  | x :: xs => by
    obtain ⟨y, hy⟩ := hg x
    obtain ⟨ys, hys⟩ := mapM_total g hg xs
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]; rfl⟩

/-- Fusing two maps, the first of which cannot fail. -/
theorem mapM_fusion {ε α β γ : Type} (g : α → Except ε β) (f : β → Except ε γ)
    (hg : ∀ x, ∃ y, g x = .ok y) :
    ∀ xs : List α, (xs.mapM g >>= fun ys => ys.mapM f) = xs.mapM (fun x => g x >>= f)
  | [] => rfl
  | x :: xs => by
    obtain ⟨y, hy⟩ := hg x
    obtain ⟨ys, hys⟩ := mapM_total g hg xs
    have ih := mapM_fusion g f hg xs
    rw [hys] at ih
    simp only [List.mapM_cons, hy, hys] at ih ⊢
    cases hf : f y <;> simp_all [bind, Except.bind, pure, Except.pure] <;> rfl

/-- Without the side condition fusion changes which error is reported. -/
theorem mapM_fusion_needs_total :
    let g : Nat → Except String Nat := fun x => if x = 1 then .error "g" else .ok x
    let f : Nat → Except String Nat := fun _ => .error "f"
    ([0, 1].mapM g >>= fun ys => ys.mapM f) ≠ [0, 1].mapM (fun x => g x >>= f) := by
  intro g f h
  have l : ([0, 1].mapM g >>= fun ys => ys.mapM f) = .error "g" := rfl
  have r : [0, 1].mapM (fun x => g x >>= f) = .error "f" := rfl
  rw [l, r] at h
  injection h with h
  exact absurd h (by decide)

theorem Vals.toList_ofList : (l : List Val) → (Vals.ofList l).toList = l
  | [] => rfl
  | x :: l => by simp [Vals.ofList, Vals.toList, Vals.toList_ofList l]

theorem toListV_val {t : Ty} (v : Ty.denote D (.list t)) :
    (toListV v).map (fun x : Ty.denote D t => x.1) = v.1.items := by
  unfold toListV
  rw [List.map_map]
  conv => rhs; rw [← List.attach_map_subtype_val v.1.items]
  apply List.map_congr_left
  intro ⟨x, hx⟩ _
  rfl

theorem denote_list_ext {t : Ty} : ∀ {l1 l2 : List (Ty.denote D t)},
    l1.map (fun x => x.1) = l2.map (fun x => x.1) → l1 = l2
  | [], [], _ => rfl
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [Subtype.ext h.1, denote_list_ext h.2]

theorem toListV_ofListV {t : Ty} (l : List (Ty.denote D t)) : toListV (ofListV l) = l := by
  apply denote_list_ext
  rw [toListV_val]
  simp [ofListV, Val.items, Vals.toList_ofList]

/-- `map f (map g e)` evaluates as one map of `g` then `f`, when `g` cannot fail. -/
theorem eval_map_map {me : Sig} {Φ : List FTy} {Γ : List Ty} {a b c : Ty} (calls : CallEnv D S)
    (f : FArg D S me Φ Γ ⟨[b], c⟩) (g : FArg D S me Φ Γ ⟨[a], b⟩) (e : Tm D S me Φ Γ (.list a))
    (self : SelfFn D me) (φ : FEnv D Φ) (ρ : Env D Γ)
    (hg : ∀ x, ∃ y, evalFArg calls g self φ ρ (.cons x .nil) = .ok y) :
    eval calls (.map f (.map g e)) self φ ρ = (do
      let l ← eval calls e self φ ρ
      let ys ← liftErr ((toListV l).mapM fun x =>
        evalFArg calls g self φ ρ (.cons x .nil) >>= fun y => evalFArg calls f self φ ρ (.cons y .nil))
      .ok (ofListV ys)) := by
  have hf := mapM_fusion _ (fun y => evalFArg calls f self φ ρ (.cons y .nil)) hg
  cases he : eval calls e self φ ρ with
  | error x => simp only [eval, he, bind, Except.bind]
  | ok l =>
    obtain ⟨ys, hys⟩ := mapM_total _ hg (toListV l)
    have h2 := hf (toListV l)
    rw [hys] at h2
    simp only [bind, Except.bind] at h2
    simp only [eval, he, hys, liftErr, toListV_ofListV, bind, Except.bind]
    rw [← h2]

/-! ### JSON round trip for scalars -/

theorem fromJ_toJ_str (n : Nat) (p : String) (s : String) :
    fromJ D (n + 1) .str (toJ (D := D) .str (.str s)).1 p = .ok ⟨.str s, .str s⟩ := rfl

theorem fromJ_toJ_bool (n : Nat) (p : String) (b : Bool) :
    fromJ D (n + 1) .bool (toJ (D := D) .bool (.bool b)).1 p = .ok ⟨.bool b, .bool b⟩ := rfl

theorem fromJ_toJ_num (n : Nat) (p : String) (q : Rat) :
    fromJ D (n + 1) .num (toJ (D := D) .num (.num q)).1 p = .ok ⟨.num q, .num q⟩ := rfl

theorem fromJ_toJ_int (n : Nat) (p : String) (lo hi z : Int) (h : lo ≤ z ∧ z ≤ hi) :
    fromJ D (n + 1) (.int lo hi) (toJ (D := D) (.int lo hi) (.int z)).1 p =
      .ok ⟨.int z, .int h.1 h.2⟩ := by
  have e : fromJ D (n + 1) (.int lo hi) (toJ (D := D) (.int lo hi) (.int z)).1 p =
      (if h : ((z : Rat).den = 1 ∧ lo ≤ (z : Rat).num ∧ (z : Rat).num ≤ hi) then
        .ok ⟨.int (z : Rat).num, .int h.2.1 h.2.2⟩
      else .error s!"expected an integer in {lo}..{hi} at {p}") := rfl
  rw [e, dite_eq_left (by simp [h.1, h.2])]
  simp

/-- Viewing a JSON value as its kind and building it back gives the value. -/
theorem jsonOf_jsonView (v : Ty.denote D .json) :
    Prim.apply .jsonOf (.cons ⟨v.1, v.2.json_inv⟩ .nil) = .ok v := rfl

end Exegra.Fn
