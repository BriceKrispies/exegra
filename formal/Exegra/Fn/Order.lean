import Exegra.Fn.Ty

/-!
The total order of values (docs/business-language.md, 4.6), defined by structure: numbers by value,
strings by Unicode scalar value, `false < true`, lists, records and maps lexicographically, sums by
variant position and then payload, `none` before any `some`, `ok` before `err`. Values of
different constructors (never both of one type) are ordered by constructor, so the order is total
on the whole domain.

Proved here: the order agrees with equality (`Val.cmp_eq_iff`) and is antisymmetric
(`Val.cmp_swap`). Transitivity is not proved yet.
-/

namespace Exegra.Fn

/-- A three-way comparison from a decidable strict order. -/
def cmpOf {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] [DecidableEq α] (a b : α) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

/-- The laws of a strict order that make `cmpOf` an order agreeing with equality. -/
structure StrictLaws (α : Type) [LT α] : Prop where
  irrefl : ∀ a : α, ¬ a < a
  asymm : ∀ a b : α, a < b → ¬ b < a
  total : ∀ a b : α, ¬ a < b → a ≠ b → b < a

theorem cmpOf_eq_iff {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] [DecidableEq α]
    (L : StrictLaws α) (a b : α) : cmpOf a b = .eq ↔ a = b := by
  unfold cmpOf
  constructor
  · intro h
    by_cases h1 : a < b
    · simp [h1] at h
    · by_cases h2 : a = b
      · exact h2
      · simp [h1, h2] at h
  · intro h; subst h; simp [L.irrefl]

theorem cmpOf_swap {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] [DecidableEq α]
    (L : StrictLaws α) (a b : α) : cmpOf b a = (cmpOf a b).swap := by
  unfold cmpOf
  by_cases h1 : a < b
  · have h2 : ¬ b < a := L.asymm a b h1
    have h3 : b ≠ a := fun h => by subst h; exact L.irrefl _ h1
    simp [h1, h2, h3, Ordering.swap]
  · by_cases h2 : a = b
    · subst h2; simp [L.irrefl, Ordering.swap]
    · have h3 : b < a := L.total a b h1 h2
      simp [h1, h2, h3, Ordering.swap]

theorem intLaws : StrictLaws Int :=
  ⟨fun a => Int.lt_irrefl a, fun _ _ h => by omega, fun _ _ h1 h2 => by omega⟩

theorem natLaws : StrictLaws Nat :=
  ⟨fun a => Nat.lt_irrefl a, fun _ _ h => by omega, fun _ _ h1 h2 => by omega⟩

theorem ratLaws : StrictLaws Rat where
  irrefl _ := Rat.lt_irrefl
  asymm _ _ h := Rat.not_lt.mpr (Rat.le_of_lt h)
  total a b h1 h2 := by
    have hle : b ≤ a := Rat.not_lt.mp h1
    rcases (Rat.le_iff_lt_or_eq).mp hle with h | h
    · exact h
    · exact absurd h.symm h2

/-- Lexicographic order of character lists by scalar value. -/
def charsCmp : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match cmpOf a.val.toNat b.val.toNat with
    | .eq => charsCmp as bs
    | o => o

theorem charsCmp_eq_iff : ∀ a b : List Char, charsCmp a b = .eq ↔ a = b
  | [], [] => by simp [charsCmp]
  | [], _ :: _ => by simp [charsCmp]
  | _ :: _, [] => by simp [charsCmp]
  | a :: as, b :: bs => by
    unfold charsCmp
    have hc := cmpOf_eq_iff natLaws a.val.toNat b.val.toNat
    have ih := charsCmp_eq_iff as bs
    split
    · rename_i h
      have hab : a = b := Char.ext (UInt32.toNat_inj.mp (hc.mp h))
      simp [ih, hab]
    · rename_i o hne
      constructor
      · intro h'; exact absurd h' hne
      · intro h'; cases h'; exact absurd (hc.mpr rfl) hne

theorem charsCmp_swap : ∀ a b : List Char, charsCmp b a = (charsCmp a b).swap
  | [], [] => by simp [charsCmp, Ordering.swap]
  | [], _ :: _ => by simp [charsCmp, Ordering.swap]
  | _ :: _, [] => by simp [charsCmp, Ordering.swap]
  | a :: as, b :: bs => by
    simp only [charsCmp]
    rw [cmpOf_swap natLaws a.val.toNat b.val.toNat]
    have ih := charsCmp_swap as bs
    cases h : cmpOf a.val.toNat b.val.toNat <;> simp [Ordering.swap, ih]

/-- Strings by Unicode scalar value. -/
def strCmp (a b : String) : Ordering := charsCmp a.toList b.toList

theorem strCmp_eq_iff (a b : String) : strCmp a b = .eq ↔ a = b := by
  unfold strCmp; rw [charsCmp_eq_iff]; exact String.toList_inj

theorem strCmp_swap (a b : String) : strCmp b a = (strCmp a b).swap := charsCmp_swap _ _

/-- The constructor position of a value. -/
def Val.tag : Val → Nat
  | .unit => 0 | .bool _ => 1 | .int _ => 2 | .num _ => 3 | .dec _ => 4 | .str _ => 5
  | .list _ => 6 | .map _ => 7 | .rcd _ => 8 | .inj _ _ => 9 | .none => 10 | .some _ => 11
  | .ok _ => 12 | .err _ => 13

mutual
/-- The total order of values. -/
def Val.cmp : Val → Val → Ordering
  | .unit, .unit => .eq
  | .bool a, .bool b => cmpOf a.toNat b.toNat
  | .int a, .int b => cmpOf a b
  | .num a, .num b => cmpOf a b
  | .dec a, .dec b => cmpOf a b
  | .str a, .str b => strCmp a b
  | .list a, .list b => Vals.cmp a b
  | .map a, .map b => Vals.cmp a b
  | .rcd a, .rcd b => Vals.cmp a b
  | .inj i x, .inj j y =>
    match cmpOf i j with
    | .eq => Val.cmp x y
    | o => o
  | .none, .none => .eq
  | .some x, .some y => Val.cmp x y
  | .ok x, .ok y => Val.cmp x y
  | .err x, .err y => Val.cmp x y
  | a, b => cmpOf a.tag b.tag

/-- Lexicographic order of value sequences; a sequence is before a longer one it begins. -/
def Vals.cmp : Vals → Vals → Ordering
  | .nil, .nil => .eq
  | .nil, .cons _ _ => .lt
  | .cons _ _, .nil => .gt
  | .cons x xs, .cons y ys =>
    match Val.cmp x y with
    | .eq => Vals.cmp xs ys
    | o => o
end

theorem boolToNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

mutual
theorem Val.cmp_eq_iff : ∀ a b : Val, Val.cmp a b = .eq ↔ a = b
  | .unit, .unit => by simp [Val.cmp]
  | .bool a, .bool b => by
    simp only [Val.cmp, cmpOf_eq_iff natLaws, Val.bool.injEq]
    exact ⟨boolToNat_inj, fun h => h ▸ rfl⟩
  | .int a, .int b => by simp only [Val.cmp, cmpOf_eq_iff intLaws, Val.int.injEq]
  | .num a, .num b => by simp only [Val.cmp, cmpOf_eq_iff ratLaws, Val.num.injEq]
  | .dec a, .dec b => by simp only [Val.cmp, cmpOf_eq_iff intLaws, Val.dec.injEq]
  | .str a, .str b => by simp only [Val.cmp, strCmp_eq_iff, Val.str.injEq]
  | .list a, .list b => by simp only [Val.cmp, Vals.cmp_eq_iff a b, Val.list.injEq]
  | .map a, .map b => by simp only [Val.cmp, Vals.cmp_eq_iff a b, Val.map.injEq]
  | .rcd a, .rcd b => by simp only [Val.cmp, Vals.cmp_eq_iff a b, Val.rcd.injEq]
  | .inj i x, .inj j y => by
    simp only [Val.cmp, Val.inj.injEq]
    have hc := cmpOf_eq_iff natLaws i j
    have ih := Val.cmp_eq_iff x y
    split
    · rename_i h; exact ⟨fun e => ⟨hc.mp h, ih.mp e⟩, fun e => ih.mpr e.2⟩
    · rename_i o hne
      constructor
      · intro e; exact absurd e hne
      · intro e; exact absurd (hc.mpr e.1) hne
  | .none, .none => by simp [Val.cmp]
  | .some x, .some y => by simp only [Val.cmp, Val.cmp_eq_iff x y, Val.some.injEq]
  | .ok x, .ok y => by simp only [Val.cmp, Val.cmp_eq_iff x y, Val.ok.injEq]
  | .err x, .err y => by simp only [Val.cmp, Val.cmp_eq_iff x y, Val.err.injEq]
  | .unit, .bool _ | .unit, .int _ | .unit, .num _ | .unit, .dec _ | .unit, .str _
  | .unit, .list _ | .unit, .map _ | .unit, .rcd _ | .unit, .inj _ _ | .unit, .none
  | .unit, .some _ | .unit, .ok _ | .unit, .err _
  | .bool _, .unit | .bool _, .int _ | .bool _, .num _ | .bool _, .dec _ | .bool _, .str _
  | .bool _, .list _ | .bool _, .map _ | .bool _, .rcd _ | .bool _, .inj _ _ | .bool _, .none
  | .bool _, .some _ | .bool _, .ok _ | .bool _, .err _
  | .int _, .unit | .int _, .bool _ | .int _, .num _ | .int _, .dec _ | .int _, .str _
  | .int _, .list _ | .int _, .map _ | .int _, .rcd _ | .int _, .inj _ _ | .int _, .none
  | .int _, .some _ | .int _, .ok _ | .int _, .err _
  | .num _, .unit | .num _, .bool _ | .num _, .int _ | .num _, .dec _ | .num _, .str _
  | .num _, .list _ | .num _, .map _ | .num _, .rcd _ | .num _, .inj _ _ | .num _, .none
  | .num _, .some _ | .num _, .ok _ | .num _, .err _
  | .dec _, .unit | .dec _, .bool _ | .dec _, .int _ | .dec _, .num _ | .dec _, .str _
  | .dec _, .list _ | .dec _, .map _ | .dec _, .rcd _ | .dec _, .inj _ _ | .dec _, .none
  | .dec _, .some _ | .dec _, .ok _ | .dec _, .err _
  | .str _, .unit | .str _, .bool _ | .str _, .int _ | .str _, .num _ | .str _, .dec _
  | .str _, .list _ | .str _, .map _ | .str _, .rcd _ | .str _, .inj _ _ | .str _, .none
  | .str _, .some _ | .str _, .ok _ | .str _, .err _
  | .list _, .unit | .list _, .bool _ | .list _, .int _ | .list _, .num _ | .list _, .dec _
  | .list _, .str _ | .list _, .map _ | .list _, .rcd _ | .list _, .inj _ _ | .list _, .none
  | .list _, .some _ | .list _, .ok _ | .list _, .err _
  | .map _, .unit | .map _, .bool _ | .map _, .int _ | .map _, .num _ | .map _, .dec _
  | .map _, .str _ | .map _, .list _ | .map _, .rcd _ | .map _, .inj _ _ | .map _, .none
  | .map _, .some _ | .map _, .ok _ | .map _, .err _
  | .rcd _, .unit | .rcd _, .bool _ | .rcd _, .int _ | .rcd _, .num _ | .rcd _, .dec _
  | .rcd _, .str _ | .rcd _, .list _ | .rcd _, .map _ | .rcd _, .inj _ _ | .rcd _, .none
  | .rcd _, .some _ | .rcd _, .ok _ | .rcd _, .err _
  | .inj _ _, .unit | .inj _ _, .bool _ | .inj _ _, .int _ | .inj _ _, .num _ | .inj _ _, .dec _
  | .inj _ _, .str _ | .inj _ _, .list _ | .inj _ _, .map _ | .inj _ _, .rcd _ | .inj _ _, .none
  | .inj _ _, .some _ | .inj _ _, .ok _ | .inj _ _, .err _
  | .none, .unit | .none, .bool _ | .none, .int _ | .none, .num _ | .none, .dec _
  | .none, .str _ | .none, .list _ | .none, .map _ | .none, .rcd _ | .none, .inj _ _
  | .none, .some _ | .none, .ok _ | .none, .err _
  | .some _, .unit | .some _, .bool _ | .some _, .int _ | .some _, .num _ | .some _, .dec _
  | .some _, .str _ | .some _, .list _ | .some _, .map _ | .some _, .rcd _ | .some _, .inj _ _
  | .some _, .none | .some _, .ok _ | .some _, .err _
  | .ok _, .unit | .ok _, .bool _ | .ok _, .int _ | .ok _, .num _ | .ok _, .dec _
  | .ok _, .str _ | .ok _, .list _ | .ok _, .map _ | .ok _, .rcd _ | .ok _, .inj _ _
  | .ok _, .none | .ok _, .some _ | .ok _, .err _
  | .err _, .unit | .err _, .bool _ | .err _, .int _ | .err _, .num _ | .err _, .dec _
  | .err _, .str _ | .err _, .list _ | .err _, .map _ | .err _, .rcd _ | .err _, .inj _ _
  | .err _, .none | .err _, .some _ | .err _, .ok _ => by
    simp [Val.cmp, Val.tag, cmpOf]

theorem Vals.cmp_eq_iff : ∀ a b : Vals, Vals.cmp a b = .eq ↔ a = b
  | .nil, .nil => by simp [Vals.cmp]
  | .nil, .cons _ _ => by simp [Vals.cmp]
  | .cons _ _, .nil => by simp [Vals.cmp]
  | .cons x xs, .cons y ys => by
    simp only [Vals.cmp, Vals.cons.injEq]
    have ih1 := Val.cmp_eq_iff x y
    have ih2 := Vals.cmp_eq_iff xs ys
    split
    · rename_i h; exact ⟨fun e => ⟨ih1.mp h, ih2.mp e⟩, fun e => ih2.mpr e.2⟩
    · rename_i o hne
      constructor
      · intro e; exact absurd e hne
      · intro e; exact absurd (ih1.mpr e.1) hne
end

mutual
theorem Val.cmp_swap : ∀ a b : Val, Val.cmp b a = (Val.cmp a b).swap
  | .unit, .unit => by simp [Val.cmp, Ordering.swap]
  | .bool a, .bool b => by simp only [Val.cmp]; exact cmpOf_swap natLaws _ _
  | .int a, .int b => by simp only [Val.cmp]; exact cmpOf_swap intLaws _ _
  | .num a, .num b => by simp only [Val.cmp]; exact cmpOf_swap ratLaws _ _
  | .dec a, .dec b => by simp only [Val.cmp]; exact cmpOf_swap intLaws _ _
  | .str a, .str b => by simp only [Val.cmp]; exact strCmp_swap _ _
  | .list a, .list b => by simp only [Val.cmp]; exact Vals.cmp_swap a b
  | .map a, .map b => by simp only [Val.cmp]; exact Vals.cmp_swap a b
  | .rcd a, .rcd b => by simp only [Val.cmp]; exact Vals.cmp_swap a b
  | .inj i x, .inj j y => by
    simp only [Val.cmp]
    rw [cmpOf_swap natLaws i j]
    have ih := Val.cmp_swap x y
    cases cmpOf i j <;> simp [Ordering.swap, ih]
  | .none, .none => by simp [Val.cmp, Ordering.swap]
  | .some x, .some y => by simp only [Val.cmp]; exact Val.cmp_swap x y
  | .ok x, .ok y => by simp only [Val.cmp]; exact Val.cmp_swap x y
  | .err x, .err y => by simp only [Val.cmp]; exact Val.cmp_swap x y
  | .unit, .bool _ | .unit, .int _ | .unit, .num _ | .unit, .dec _
  | .unit, .str _ | .unit, .list _ | .unit, .map _ | .unit, .rcd _
  | .unit, .inj _ _ | .unit, .none | .unit, .some _ | .unit, .ok _
  | .unit, .err _ | .bool _, .unit | .bool _, .int _ | .bool _, .num _
  | .bool _, .dec _ | .bool _, .str _ | .bool _, .list _ | .bool _, .map _
  | .bool _, .rcd _ | .bool _, .inj _ _ | .bool _, .none | .bool _, .some _
  | .bool _, .ok _ | .bool _, .err _ | .int _, .unit | .int _, .bool _
  | .int _, .num _ | .int _, .dec _ | .int _, .str _ | .int _, .list _
  | .int _, .map _ | .int _, .rcd _ | .int _, .inj _ _ | .int _, .none
  | .int _, .some _ | .int _, .ok _ | .int _, .err _ | .num _, .unit
  | .num _, .bool _ | .num _, .int _ | .num _, .dec _ | .num _, .str _
  | .num _, .list _ | .num _, .map _ | .num _, .rcd _ | .num _, .inj _ _
  | .num _, .none | .num _, .some _ | .num _, .ok _ | .num _, .err _
  | .dec _, .unit | .dec _, .bool _ | .dec _, .int _ | .dec _, .num _
  | .dec _, .str _ | .dec _, .list _ | .dec _, .map _ | .dec _, .rcd _
  | .dec _, .inj _ _ | .dec _, .none | .dec _, .some _ | .dec _, .ok _
  | .dec _, .err _ | .str _, .unit | .str _, .bool _ | .str _, .int _
  | .str _, .num _ | .str _, .dec _ | .str _, .list _ | .str _, .map _
  | .str _, .rcd _ | .str _, .inj _ _ | .str _, .none | .str _, .some _
  | .str _, .ok _ | .str _, .err _ | .list _, .unit | .list _, .bool _
  | .list _, .int _ | .list _, .num _ | .list _, .dec _ | .list _, .str _
  | .list _, .map _ | .list _, .rcd _ | .list _, .inj _ _ | .list _, .none
  | .list _, .some _ | .list _, .ok _ | .list _, .err _ | .map _, .unit
  | .map _, .bool _ | .map _, .int _ | .map _, .num _ | .map _, .dec _
  | .map _, .str _ | .map _, .list _ | .map _, .rcd _ | .map _, .inj _ _
  | .map _, .none | .map _, .some _ | .map _, .ok _ | .map _, .err _
  | .rcd _, .unit | .rcd _, .bool _ | .rcd _, .int _ | .rcd _, .num _
  | .rcd _, .dec _ | .rcd _, .str _ | .rcd _, .list _ | .rcd _, .map _
  | .rcd _, .inj _ _ | .rcd _, .none | .rcd _, .some _ | .rcd _, .ok _
  | .rcd _, .err _ | .inj _ _, .unit | .inj _ _, .bool _ | .inj _ _, .int _
  | .inj _ _, .num _ | .inj _ _, .dec _ | .inj _ _, .str _ | .inj _ _, .list _
  | .inj _ _, .map _ | .inj _ _, .rcd _ | .inj _ _, .none | .inj _ _, .some _
  | .inj _ _, .ok _ | .inj _ _, .err _ | .none, .unit | .none, .bool _
  | .none, .int _ | .none, .num _ | .none, .dec _ | .none, .str _
  | .none, .list _ | .none, .map _ | .none, .rcd _ | .none, .inj _ _
  | .none, .some _ | .none, .ok _ | .none, .err _ | .some _, .unit
  | .some _, .bool _ | .some _, .int _ | .some _, .num _ | .some _, .dec _
  | .some _, .str _ | .some _, .list _ | .some _, .map _ | .some _, .rcd _
  | .some _, .inj _ _ | .some _, .none | .some _, .ok _ | .some _, .err _
  | .ok _, .unit | .ok _, .bool _ | .ok _, .int _ | .ok _, .num _
  | .ok _, .dec _ | .ok _, .str _ | .ok _, .list _ | .ok _, .map _
  | .ok _, .rcd _ | .ok _, .inj _ _ | .ok _, .none | .ok _, .some _
  | .ok _, .err _ | .err _, .unit | .err _, .bool _ | .err _, .int _
  | .err _, .num _ | .err _, .dec _ | .err _, .str _ | .err _, .list _
  | .err _, .map _ | .err _, .rcd _ | .err _, .inj _ _ | .err _, .none
  | .err _, .some _ | .err _, .ok _ => by
    simp [Val.cmp, Val.tag, cmpOf, Ordering.swap]

theorem Vals.cmp_swap : ∀ a b : Vals, Vals.cmp b a = (Vals.cmp a b).swap
  | .nil, .nil => by simp [Vals.cmp, Ordering.swap]
  | .nil, .cons _ _ => by simp [Vals.cmp, Ordering.swap]
  | .cons _ _, .nil => by simp [Vals.cmp, Ordering.swap]
  | .cons x xs, .cons y ys => by
    simp only [Vals.cmp]
    rw [Val.cmp_swap x y]
    have ih := Vals.cmp_swap xs ys
    cases Val.cmp x y <;> simp [Ordering.swap, ih]
end


end Exegra.Fn
