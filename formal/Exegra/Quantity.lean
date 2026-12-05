/-!
Quantity refinement across levels (docs/fidelity.md, "5. Quantity refinement").

A declared abstraction may relate one of its resources to resources of its members: the abstract
reading (the units the abstraction holds of its resource) either **equals** the sum of the members'
readings or **bounds** it (is at least that sum). The refinement check (`engine.refineBoundary`,
`Exegra/Boundary.lean`) reads both at every pair of corresponding boundary steps of its certificate
(and at the initial configurations) and compares the two aligned lists of readings with `qcheck`.

This file is the pure algebra, independent of the engine:

* `qcheck` compares an aligned list of abstract readings with a list of member readings (one list of
  numbers per position) under a relation and returns the first position that breaks it;
  `qcheck_none_iff` proves it exact.
* `bounds_trans` and `equals_trans`: the relation composes level by level. If at every position the
  abstract reading relates to the sum of the readings of `M₁ … Mₙ`, and each `Mᵢ`'s reading relates to
  the sum of its own members' readings, the abstract reading relates to the sum of the readings of all
  the finest members (the concatenation of the `Mᵢ`'s member lists). Positions are the corresponding
  points of the runs (the correspondences of the two certificates composed, which `Agrees.trans` of
  `Exegra/Boundary.lean` makes a correspondence of the top and the finest run).
* `equals_bounds`: `equals` implies `bounds`.
* `sum_perm`: the sum of the members' readings does not depend on the order the members are listed in
  (`related_perm` lifts it to the relation).
-/

namespace Exegra.Quantity

/-- How an abstract reading relates to the sum of its members' readings. -/
inductive Relation where
  | equals
  | bounds
  deriving DecidableEq, Repr

/-- The relation as a proposition: `equals` is `a = Σ ms`, `bounds` is `Σ ms ≤ a`. -/
def related : Relation → Nat → List Nat → Prop
  | .equals, a, ms => a = ms.sum
  | .bounds, a, ms => ms.sum ≤ a

/-- The relation, decided. -/
def holds : Relation → Nat → List Nat → Bool
  | .equals, a, ms => a == ms.sum
  | .bounds, a, ms => decide (ms.sum ≤ a)

theorem holds_iff (r : Relation) (a : Nat) (ms : List Nat) : holds r a ms = true ↔ related r a ms := by
  cases r <;> simp [holds, related]

/-- Compare aligned readings: the abstract readings `as` and, per position, the member readings `ms`.
The first position `≥ i` whose readings are not related (or where one list ends before the other), or
`none` when every position is related. -/
def qcheck (r : Relation) : List Nat → List (List Nat) → Nat → Option Nat
  | [], [], _ => none
  | a :: as, m :: ms, i => if holds r a m then qcheck r as ms (i + 1) else some i
  | _, _, i => some i

/-- **The comparison is exact**: no mismatch exactly when the two lists have the same length and every
corresponding pair of readings is related. -/
theorem qcheck_none_iff (r : Relation) (as : List Nat) (ms : List (List Nat)) (i : Nat) :
    qcheck r as ms i = none ↔
      as.length = ms.length ∧ ∀ (k a : Nat) (m : List Nat), as[k]? = some a → ms[k]? = some m → related r a m := by
  induction as generalizing ms i with
  | nil =>
    cases ms with
    | nil => simp [qcheck]
    | cons m ms => simp [qcheck]
  | cons a as ih =>
    cases ms with
    | nil => simp [qcheck]
    | cons m ms =>
      simp only [qcheck]
      by_cases h : holds r a m = true
      · simp only [h, ite_true, ih, List.length_cons, Nat.add_right_cancel_iff]
        constructor
        · rintro ⟨hl, hk⟩
          refine ⟨hl, ?_⟩
          intro k x y hx hy
          cases k with
          | zero =>
            simp at hx hy
            subst hx; subst hy
            exact (holds_iff r _ _).1 h
          | succ k => exact hk k x y (by simpa using hx) (by simpa using hy)
        · rintro ⟨hl, hk⟩
          exact ⟨hl, fun k x y hx hy => hk (k + 1) x y (by simpa using hx) (by simpa using hy)⟩
      · simp only [h, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff, not_and]
        intro _ hk
        exact h ((holds_iff r a m).2 (hk 0 a m rfl rfl))

/-- A reported mismatch position is never before the starting position. -/
theorem qcheck_some_ge (r : Relation) (as : List Nat) (ms : List (List Nat)) (i k : Nat)
    (h : qcheck r as ms i = some k) : i ≤ k := by
  induction as generalizing ms i with
  | nil => cases ms <;> simp_all [qcheck]
  | cons a as ih =>
    cases ms with
    | nil => simp_all [qcheck]
    | cons m ms =>
      simp only [qcheck] at h
      split at h
      · have := ih ms (i + 1) h; omega
      · simp_all

/-- The sum over a concatenation of member lists is the sum of the sums. -/
theorem sum_flatMap {ι : Type} (xs : List ι) (f : ι → List Nat) :
    (xs.flatMap f).sum = (xs.map (fun i => (f i).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- **`bounds` composes level by level**: if at every position `a` bounds the sum of the readings `m i`
of the members `i`, and each member's reading bounds the sum of its own members' readings `fine i`,
then `a` bounds the sum of all the finest members' readings. -/
theorem bounds_trans {ι P : Type} (members : List ι) (a : P → Nat) (m : ι → P → Nat)
    (fine : ι → P → List Nat)
    (h₁ : ∀ p, related .bounds (a p) (members.map (m · p)))
    (h₂ : ∀ i ∈ members, ∀ p, related .bounds (m i p) (fine i p)) :
    ∀ p, related .bounds (a p) (members.flatMap (fine · p)) := by
  intro p
  simp only [related] at *
  rw [sum_flatMap]
  have hle : ∀ xs : List ι, (∀ i ∈ xs, (fine i p).sum ≤ m i p) →
      (xs.map (fun i => (fine i p).sum)).sum ≤ (xs.map (m · p)).sum := by
    intro xs hx
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hx x (by simp)
      have h2 := ih (fun i hi => hx i (by simp [hi]))
      omega
  exact Nat.le_trans (hle members (fun i hi => h₂ i hi p)) (h₁ p)

/-- **`equals` composes level by level**: the same as `bounds_trans`, for `equals`. -/
theorem equals_trans {ι P : Type} (members : List ι) (a : P → Nat) (m : ι → P → Nat)
    (fine : ι → P → List Nat)
    (h₁ : ∀ p, related .equals (a p) (members.map (m · p)))
    (h₂ : ∀ i ∈ members, ∀ p, related .equals (m i p) (fine i p)) :
    ∀ p, related .equals (a p) (members.flatMap (fine · p)) := by
  intro p
  simp only [related] at *
  rw [sum_flatMap, h₁ p]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h₂ i hi p

/-- **`equals` implies `bounds`.** -/
theorem equals_bounds (a : Nat) (ms : List Nat) (h : related .equals a ms) : related .bounds a ms := by
  simp only [related] at *
  omega

/-- **The sum does not depend on the order of the members**: members listed in another order (a
permutation) give the same sum of readings. -/
theorem sum_perm {ρ : Type} (value : ρ → Nat) {xs ys : List ρ} (h : xs.Perm ys) :
    (xs.map value).sum = (ys.map value).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The relation does not depend on the order of the members either. -/
theorem related_perm {ρ : Type} (r : Relation) (a : Nat) (value : ρ → Nat) {xs ys : List ρ}
    (h : xs.Perm ys) : related r a (xs.map value) ↔ related r a (ys.map value) := by
  cases r <;> simp only [related, sum_perm value h]

/-! ### Axioms: only the standard ones -/

/-- info: 'Exegra.Quantity.qcheck_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.Quantity.qcheck_none_iff

/-- info: 'Exegra.Quantity.bounds_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.Quantity.bounds_trans

/-- info: 'Exegra.Quantity.equals_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.Quantity.equals_trans

/-- info: 'Exegra.Quantity.equals_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.Quantity.equals_bounds

/-- info: 'Exegra.Quantity.sum_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.Quantity.sum_perm

/-- info: 'Exegra.Quantity.related_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Exegra.Quantity.related_perm

end Exegra.Quantity
