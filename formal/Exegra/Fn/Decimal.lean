/-!
Fixed-point decimals and their rounding (docs/business-language.md, 4.5).

A decimal of scale `s` is an integer mantissa counting `10^-s`. Addition and subtraction need equal
scales and are exact. Multiplication, division and rescaling compute the exact result and round it
to the result scale with a rounding mode the term states; there is no default mode.

Rounding is defined once, on a fraction `n / d` with `d > 0` (`roundDiv`), from integer floor
division; `roundTo r u q` rounds a rational `q` to an integer count of `10^-u`. Proved here:

* `roundDiv_exact`, `roundTo_exact`: an exact value is never changed;
* `roundDiv_mono`, `roundTo_mono`: rounding is monotone;
* `roundDiv_scale`: the result depends on the fraction, not on how it is written;
* `rescale_spec`: the rescaling primitive is `roundTo` of the exact value.
-/

namespace Exegra.Fn

inductive Rounding where
  /-- toward zero -/
  | down
  /-- away from zero -/
  | up
  /-- to nearest, ties away from zero -/
  | halfUp
  /-- to nearest, ties toward zero -/
  | halfDown
  /-- to nearest, ties to the even neighbour -/
  | halfEven
  /-- toward positive infinity -/
  | ceiling
  /-- toward negative infinity -/
  | floor
  deriving DecidableEq, Repr

namespace Round

/-- Floor of `n / d` (for `d > 0`). -/
def fl (n : Int) (d : Nat) : Int := n / (d : Int)
/-- Ceiling of `n / d`. -/
def cl (n : Int) (d : Nat) : Int := -((-n) / (d : Int))
/-- Nearest to `n / d`, a tie toward positive infinity. -/
def hc (n : Int) (d : Nat) : Int := (2 * n + d) / (2 * (d : Int))
/-- Nearest to `n / d`, a tie toward negative infinity. -/
def hf (n : Int) (d : Nat) : Int := -((-2 * n + d) / (2 * (d : Int)))

end Round

open Round in
/-- Round the fraction `n / d` (`d > 0`) to an integer. -/
def roundDiv (r : Rounding) (n : Int) (d : Nat) : Int :=
  match r with
  | .floor => fl n d
  | .ceiling => cl n d
  | .down => if 0 ≤ n then fl n d else cl n d
  | .up => if 0 ≤ n then cl n d else fl n d
  | .halfUp => if 0 ≤ n then hc n d else hf n d
  | .halfDown => if 0 ≤ n then hf n d else hc n d
  | .halfEven => if hc n d % 2 = 0 then hc n d else hf n d

/-- Round a rational to an integer count of `10^-u`. -/
def roundTo (r : Rounding) (u : Nat) (q : Rat) : Int := roundDiv r (q.num * 10 ^ u) q.den

namespace Round

theorem pow10_pos (u : Nat) : 0 < 10 ^ u := Nat.pow_pos (by decide)

variable {d : Nat}

theorem fl_mono (hd : 0 < d) {n n' : Int} (h : n ≤ n') : fl n d ≤ fl n' d :=
  Int.ediv_le_ediv (by omega) h

theorem cl_mono (hd : 0 < d) {n n' : Int} (h : n ≤ n') : cl n d ≤ cl n' d := by
  unfold cl
  have := Int.ediv_le_ediv (c := (d : Int)) (by omega) (show -n' ≤ -n by omega)
  omega

theorem hc_mono (hd : 0 < d) {n n' : Int} (h : n ≤ n') : hc n d ≤ hc n' d :=
  Int.ediv_le_ediv (by omega) (by omega)

theorem hf_mono (hd : 0 < d) {n n' : Int} (h : n ≤ n') : hf n d ≤ hf n' d := by
  unfold hf
  have := Int.ediv_le_ediv (c := 2 * (d : Int)) (by omega) (show -2 * n' + d ≤ -2 * n + d by omega)
  omega

theorem fl_le_cl (hd : 0 < d) (n : Int) : fl n d ≤ cl n d := by
  unfold fl cl
  have hD : (d : Int) ≠ 0 := by omega
  have h1 := Int.ediv_mul_le n hD
  have h2 := Int.ediv_mul_le (-n) hD
  generalize n / (d : Int) = a at h1 ⊢
  generalize (-n) / (d : Int) = b at h2 ⊢
  have h3 : (a + b) * (d : Int) ≤ 0 * (d : Int) := by rw [Int.add_mul]; omega
  have := Int.le_of_mul_le_mul_right h3 (by omega)
  omega

theorem hf_le_hc (hd : 0 < d) (n : Int) : hf n d ≤ hc n d := by
  unfold hf hc
  have hD : (0 : Int) < 2 * d := by omega
  have h1 := Int.lt_ediv_add_one_mul_self (2 * n + d) hD
  have h2 := Int.lt_ediv_add_one_mul_self (-2 * n + d) hD
  generalize (2 * n + d) / (2 * (d : Int)) = a at h1 ⊢
  generalize (-2 * n + d) / (2 * (d : Int)) = b at h2 ⊢
  have h3 : 1 * (2 * (d : Int)) < (a + b + 2) * (2 * d) := by
    rw [show (a + b + 2) * (2 * (d : Int)) = (a + 1) * (2 * d) + (b + 1) * (2 * d) by
      rw [← Int.add_mul]; congr 1; omega]
    omega
  have := Int.lt_of_mul_lt_mul_right h3 (by omega)
  omega

/-- Between two different numerators no rounding to nearest can cross: the upper tie choice at
`n` is at most the lower tie choice at `n' > n`. -/
theorem hc_le_hf (hd : 0 < d) {n n' : Int} (h : n < n') : hc n d ≤ hf n' d := by
  unfold hf hc
  have hD : (2 * (d : Int)) ≠ 0 := by omega
  have h1 := Int.ediv_mul_le (2 * n + d) hD
  have h2 := Int.ediv_mul_le (-2 * n' + d) hD
  generalize (2 * n + d) / (2 * (d : Int)) = a at h1 ⊢
  generalize (-2 * n' + d) / (2 * (d : Int)) = b at h2 ⊢
  have h3 : (a + b) * (2 * (d : Int)) < 1 * (2 * d) := by rw [Int.add_mul]; omega
  have := Int.lt_of_mul_lt_mul_right h3 (by omega)
  omega

theorem cl_nonpos (hd : 0 < d) {n : Int} (h : n < 0) : cl n d ≤ 0 := by
  unfold cl
  have := Int.ediv_nonneg (a := -n) (b := (d : Int)) (by omega) (by omega)
  omega

theorem fl_nonneg {n : Int} (h : 0 ≤ n) : 0 ≤ fl n d :=
  Int.ediv_nonneg h (by omega)

theorem fl_exact (hd : 0 < d) (z : Int) : fl (z * d) d = z :=
  Int.mul_ediv_cancel z (by omega)

theorem cl_exact (hd : 0 < d) (z : Int) : cl (z * d) d = z := by
  unfold cl
  rw [← Int.neg_mul, Int.mul_ediv_cancel _ (by omega)]
  omega

theorem hc_exact (hd : 0 < d) (z : Int) : hc (z * d) d = z := by
  unfold hc
  rw [show 2 * (z * (d : Int)) + d = d + z * (2 * d) by grind]
  rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  omega

theorem hf_exact (hd : 0 < d) (z : Int) : hf (z * d) d = z := by
  unfold hf
  rw [show -2 * (z * (d : Int)) + d = d + (-z) * (2 * d) by grind]
  rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  omega

theorem mul_nonneg_iff {n : Int} {k : Nat} (hk : 0 < k) : 0 ≤ n * (k : Int) ↔ 0 ≤ n := by
  constructor
  · intro h
    by_cases hn : 0 ≤ n
    · exact hn
    · have : n * (k : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) (by omega)
      omega
  · intro h; exact Int.mul_nonneg h (by omega)

theorem fl_scale {k : Nat} (hk : 0 < k) (n : Int) (d : Nat) : fl (n * k) (d * k) = fl n d := by
  unfold fl
  rw [Int.natCast_mul, Int.mul_comm n, Int.mul_comm (d : Int)]
  exact Int.mul_ediv_mul_of_pos _ _ (by omega)

theorem cl_scale {k : Nat} (hk : 0 < k) (n : Int) (d : Nat) : cl (n * k) (d * k) = cl n d := by
  unfold cl
  rw [Int.natCast_mul, ← Int.neg_mul, Int.mul_comm (-n), Int.mul_comm (d : Int),
    Int.mul_ediv_mul_of_pos _ _ (by omega)]

theorem hc_scale {k : Nat} (hk : 0 < k) (n : Int) (d : Nat) : hc (n * k) (d * k) = hc n d := by
  unfold hc
  rw [Int.natCast_mul]
  rw [show 2 * (n * (k : Int)) + (d : Int) * k = k * (2 * n + d) by
        rw [Int.mul_add, Int.mul_comm (k : Int) (2 * n), Int.mul_assoc, Int.mul_comm (k : Int) d],
      show 2 * ((d : Int) * k) = k * (2 * d) by
        rw [Int.mul_comm (k : Int), Int.mul_assoc]]
  exact Int.mul_ediv_mul_of_pos _ _ (by omega)

theorem hf_scale {k : Nat} (hk : 0 < k) (n : Int) (d : Nat) : hf (n * k) (d * k) = hf n d := by
  unfold hf
  rw [Int.natCast_mul]
  rw [show -2 * (n * (k : Int)) + (d : Int) * k = k * (-2 * n + d) by
        rw [Int.mul_add, Int.mul_comm (k : Int) (-2 * n), Int.mul_assoc, Int.mul_comm (k : Int) d],
      show 2 * ((d : Int) * k) = k * (2 * d) by
        rw [Int.mul_comm (k : Int), Int.mul_assoc]]
  rw [Int.mul_ediv_mul_of_pos _ _ (by omega)]

end Round

open Round

/-- **Rounding never changes an exact value.** -/
theorem roundDiv_exact (r : Rounding) {d : Nat} (hd : 0 < d) (z : Int) :
    roundDiv r (z * d) d = z := by
  cases r <;> simp only [roundDiv] <;>
    simp [fl_exact hd, cl_exact hd, hc_exact hd, hf_exact hd]

/-- **Rounding is monotone** in the numerator. -/
theorem roundDiv_mono (r : Rounding) {d : Nat} (hd : 0 < d) {n n' : Int} (h : n ≤ n') :
    roundDiv r n d ≤ roundDiv r n' d := by
  cases r with
  | floor => exact fl_mono hd h
  | ceiling => exact cl_mono hd h
  | down =>
    simp only [roundDiv]
    by_cases h1 : 0 ≤ n
    · simp [h1, show 0 ≤ n' by omega, fl_mono hd h]
    · by_cases h2 : 0 ≤ n'
      · simp only [h1, h2, ite_false, ite_true]
        exact Int.le_trans (cl_nonpos hd (by omega)) (fl_nonneg h2)
      · simp [h1, h2, cl_mono hd h]
  | up =>
    simp only [roundDiv]
    by_cases h1 : 0 ≤ n
    · simp [h1, show 0 ≤ n' by omega, cl_mono hd h]
    · by_cases h2 : 0 ≤ n'
      · simp only [h1, h2, ite_false, ite_true]
        exact Int.le_trans (fl_mono hd h) (fl_le_cl hd n')
      · simp [h1, h2, fl_mono hd h]
  | halfUp =>
    simp only [roundDiv]
    by_cases h1 : 0 ≤ n
    · simp [h1, show 0 ≤ n' by omega, hc_mono hd h]
    · by_cases h2 : 0 ≤ n'
      · simp only [h1, h2, ite_false, ite_true]
        exact Int.le_trans (hf_mono hd h) (hf_le_hc hd n')
      · simp [h1, h2, hf_mono hd h]
  | halfDown =>
    simp only [roundDiv]
    by_cases h1 : 0 ≤ n
    · simp [h1, show 0 ≤ n' by omega, hf_mono hd h]
    · by_cases h2 : 0 ≤ n'
      · simp only [h1, h2, ite_false, ite_true]
        exact hc_le_hf hd (by omega)
      · simp [h1, h2, hc_mono hd h]
  | halfEven =>
    simp only [roundDiv]
    have lo : ∀ m, hf m d ≤ (if hc m d % 2 = 0 then hc m d else hf m d) := fun m => by
      split
      · exact hf_le_hc hd m
      · exact Int.le_refl _
    have hi : ∀ m, (if hc m d % 2 = 0 then hc m d else hf m d) ≤ hc m d := fun m => by
      split
      · exact Int.le_refl _
      · exact hf_le_hc hd m
    rcases Int.lt_or_eq_of_le h with hlt | heq
    · exact Int.le_trans (hi n) (Int.le_trans (hc_le_hf hd hlt) (lo n'))
    · subst heq; exact Int.le_refl _

/-- The result depends only on the fraction: scaling numerator and denominator changes nothing. -/
theorem roundDiv_scale (r : Rounding) {k : Nat} (hk : 0 < k) (n : Int) (d : Nat) :
    roundDiv r (n * k) (d * k) = roundDiv r n d := by
  cases r <;> simp only [roundDiv, fl_scale hk, cl_scale hk, hc_scale hk, hf_scale hk,
    mul_nonneg_iff hk]

/-- A rational `z / d` is its reduced fraction scaled by a positive factor. -/
theorem div_num_den (z : Int) {d : Nat} (hd : 0 < d) :
    ∃ k : Nat, 0 < k ∧ z = ((z : Rat) / (d : Rat)).num * k ∧ d = ((z : Rat) / (d : Rat)).den * k := by
  have hq : (z : Rat) / (d : Rat) = Rat.divInt z d := by
    rw [Rat.divInt_eq_div]; rfl
  generalize hQ : (z : Rat) / (d : Rat) = q
  rw [hQ] at hq
  obtain ⟨n', d', z', c⟩ := q
  obtain ⟨m, hm0, hz, hdm⟩ := Rat.divInt_num_den (n := z) (d := (d : Int)) (by omega) hq.symm
  have hd' : 0 < d' := Nat.pos_of_ne_zero z'
  have hmpos : 0 < m := by
    rcases Int.lt_or_gt_of_ne hm0 with h | h
    · have : (d' : Int) * m < 0 := Int.mul_neg_of_pos_of_neg (by omega) h
      omega
    · exact h
  refine ⟨m.toNat, by omega, ?_, ?_⟩
  · simp only; rw [Int.toNat_of_nonneg (by omega)]; exact hz
  · simp only
    have : ((d' * m.toNat : Nat) : Int) = (d : Int) := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega)]; exact hdm.symm
    omega

/-- Rounding a rational given as a fraction rounds that fraction. -/
theorem roundTo_div (r : Rounding) (u : Nat) (z : Int) {d : Nat} (hd : 0 < d) :
    roundTo r u ((z : Rat) / (d : Rat)) = roundDiv r (z * 10 ^ u) d := by
  obtain ⟨k, hk, hz, hdk⟩ := div_num_den z hd
  unfold roundTo
  generalize (z : Rat) / (d : Rat) = q at hz hdk
  rw [← roundDiv_scale r hk, hz, ← hdk]
  congr 1
  rw [Int.mul_assoc, Int.mul_comm (10 ^ u : Int) (k : Int), ← Int.mul_assoc]

/-- **Rounding never changes an exact value**, on rationals: `z / 10^u` rounds to `z` at scale `u`. -/
theorem roundTo_exact (r : Rounding) (u : Nat) (z : Int) :
    roundTo r u ((z : Rat) / ((10 ^ u : Nat) : Rat)) = z := by
  rw [roundTo_div r u z ((pow10_pos u))]
  have := roundDiv_exact r (d := 10 ^ u) ((pow10_pos u)) z
  rw [Int.natCast_pow] at this
  simpa using this

/-- **Rounding is monotone** on rationals. -/
theorem roundTo_mono (r : Rounding) (u : Nat) {q q' : Rat} (h : q ≤ q') :
    roundTo r u q ≤ roundTo r u q' := by
  unfold roundTo
  have hq := q.den_pos
  have hq' := q'.den_pos
  rw [← roundDiv_scale r hq' (q.num * 10 ^ u) q.den,
    ← roundDiv_scale r hq (q'.num * 10 ^ u) q'.den, Nat.mul_comm q'.den q.den]
  apply roundDiv_mono r (Nat.mul_pos hq hq')
  have hle := (Rat.le_iff q q').mp h
  have hp : (0 : Int) ≤ 10 ^ u := Int.pow_nonneg (by omega)
  have := Int.mul_le_mul_of_nonneg_right hle hp
  calc q.num * 10 ^ u * (q'.den : Int) = q.num * q'.den * 10 ^ u := by
        rw [Int.mul_assoc, Int.mul_comm (10 ^ u : Int), ← Int.mul_assoc]
    _ ≤ q'.num * q.den * 10 ^ u := this
    _ = q'.num * 10 ^ u * (q.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (q.den : Int), ← Int.mul_assoc]

/-! ### The decimal primitives -/

/-- Change the scale of a mantissa from `s` to `u`: exact when `u ≥ s`, rounded with `r` otherwise. -/
def rescale (s u : Nat) (r : Rounding) (m : Int) : Int :=
  if s ≤ u then m * 10 ^ (u - s) else roundDiv r m (10 ^ (s - u))

/-- The exact product of mantissas of scales `s` and `t`, at scale `u`. -/
def decMul (s t u : Nat) (r : Rounding) (a b : Int) : Int := rescale (s + t) u r (a * b)

/-- The quotient of mantissas of scales `s` and `t` (`b ≠ 0`), rounded to scale `u`. -/
def decDiv (s t u : Nat) (r : Rounding) (a b : Int) : Int :=
  let n := a * 10 ^ (t + u)
  let d := b * 10 ^ s
  if d < 0 then roundDiv r (-n) (-d).toNat else roundDiv r n d.toNat

/-- **The rescaling primitive rounds the exact value**: rescaling `m` from scale `s` to `u` is
`roundTo r u (m / 10^s)`. -/
theorem rescale_spec (s u : Nat) (r : Rounding) (m : Int) :
    rescale s u r m = roundTo r u ((m : Rat) / ((10 ^ s : Nat) : Rat)) := by
  rw [roundTo_div r u m ((pow10_pos s))]
  unfold rescale
  split
  · rename_i h
    have hpos : 0 < 10 ^ s := (pow10_pos s)
    rw [show m * (10 : Int) ^ u = m * 10 ^ (u - s) * ((10 ^ s : Nat) : Int) by
      rw [Int.mul_assoc, Int.natCast_pow, show ((10 : Nat) : Int) = 10 from rfl, ← Int.pow_add,
        Nat.sub_add_cancel h]]
    exact (roundDiv_exact r hpos _).symm
  · rename_i h
    have hk : 0 < 10 ^ u := (pow10_pos u)
    rw [← roundDiv_scale r hk m (10 ^ (s - u))]
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega), Int.natCast_pow]
    rfl

end Exegra.Fn
