import Mathlib

namespace A292764Salvage

/-- The parity correction removes the forcing term from Zimmermann's recurrence. -/
def corrected (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * a n + if Odd n then 15 else 17

theorem corrected_pos (a : ℕ → ℕ) (n : ℕ) : 0 < corrected a n := by
  unfold corrected
  split_ifs <;> omega

theorem corrected_homogeneous (a : ℕ → ℕ)
    (h : ∀ n ≥ 9, a n = a (n - 1) + 2 * a (n - 3) +
      (if Odd n then 18 else 14)) (n : ℕ) (hn : 9 ≤ n) :
    corrected a n = corrected a (n - 1) + 2 * corrected a (n - 3) := by
  have hr := h n hn
  have hp1 : Odd (n - 1) ↔ ¬ Odd n := by
    simp only [Nat.odd_iff]
    omega
  have hp3 : Odd (n - 3) ↔ ¬ Odd n := by
    simp only [Nat.odd_iff]
    omega
  simp only [corrected, hp1, hp3]
  by_cases ho : Odd n
  · simp only [ho, if_true, not_true_eq_false, if_false] at hr ⊢
    omega
  · simp only [ho, if_false, not_false_eq_true, if_true] at hr ⊢
    omega

theorem corrected_shift (a : ℕ → ℕ)
    (h : ∀ n ≥ 9, a n = a (n - 1) + 2 * a (n - 3) +
      (if Odd n then 18 else 14)) (k : ℕ) :
    corrected a (k + 9) = corrected a (k + 8) + 2 * corrected a (k + 6) := by
  simpa using corrected_homogeneous a h (k + 9) (by omega)

theorem characteristic_root_gt_one (z : ℝ)
    (heq : z ^ 3 = z ^ 2 + 2) : 1 < z := by
  by_contra hn
  have hle : z ≤ 1 := by linarith
  nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1 - z by linarith)]

theorem characteristic_root_unique (x y : ℝ) (hx : 1 < x) (hy : 1 < y)
    (ex : x ^ 3 = x ^ 2 + 2) (ey : y ^ 3 = y ^ 2 + 2) : x = y := by
  have hfactor : (x - y) * (x ^ 2 + x * y + y ^ 2 - x - y) = 0 := by
    nlinarith
  have hpos : 0 < x ^ 2 + x * y + y ^ 2 - x - y := by
    nlinarith [mul_pos (show 0 < x by linarith) (show 0 < y by linarith),
      mul_pos (show 0 < x by linarith) (show 0 < x - 1 by linarith),
      mul_pos (show 0 < y by linarith) (show 0 < y - 1 by linarith)]
  rcases mul_eq_zero.mp hfactor with h | h
  · linarith
  · linarith

/-- A positive left eigenfunctional of the companion recurrence. -/
def weight (z x y w : ℝ) : ℝ := x + (z - 1) * y + z * (z - 1) * w

theorem weight_pos (z x y w : ℝ) (hz : 1 < z)
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) : 0 < weight z x y w := by
  unfold weight
  positivity

theorem weight_step (z x y w : ℝ) (hz : z ^ 3 = z ^ 2 + 2) :
    weight z (x + 2 * w) x y = z * weight z x y w := by
  unfold weight
  have he : z ^ 3 - z ^ 2 - 2 = 0 := by linarith
  have hm := congrArg (fun t : ℝ => t * w) he
  nlinarith

theorem characteristic_factor (z t : ℝ) (hz : z ^ 3 = z ^ 2 + 2) :
    t ^ 3 - t ^ 2 - 2 =
      (t - z) * (t ^ 2 + (z - 1) * t + z * (z - 1)) := by
  nlinarith

theorem characteristic_root_lt_two (z : ℝ) (hz : 1 < z)
    (heq : z ^ 3 = z ^ 2 + 2) : z < 2 := by
  by_contra hn
  have hle : 2 ≤ z := by linarith
  nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ z - 2 by linarith)]

theorem quadratic_discriminant_neg (z : ℝ) (hz : 1 < z) :
    (z - 1) ^ 2 - 4 * (z * (z - 1)) < 0 := by
  have hp : 0 < (z - 1) * (3 * z + 1) := by positivity
  nlinarith

theorem conjugate_modulus_lt (z : ℝ) (hz : 1 < z) :
    Real.sqrt (z * (z - 1)) < z := by
  apply (Real.sqrt_lt' (show 0 < z by linarith)).2
  nlinarith

end A292764Salvage
