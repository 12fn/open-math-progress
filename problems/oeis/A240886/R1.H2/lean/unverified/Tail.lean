import Prefix
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

lemma excess (k : ℕ) : (k : ℚ) ≤ 3 * (8/7 : ℚ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 7
    · interval_cases k <;> norm_num
    · rw [pow_succ]
      have := (show (7:ℚ) ≤ k by exact_mod_cast le_of_not_gt hk)
      push_cast
      linarith

lemma linear_major (s c : ℕ) :
    (s : ℚ) ≤ c + 3 / (8/7 : ℚ)^c * (8/7 : ℚ)^s := by
  by_cases h : s ≤ c
  · exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    push_cast
    exact add_le_add le_rfl (excess k)

lemma decay {w : ℕ} (hw : 1066 ≤ w) :
    (169/168 : ℚ)^w / (8/7 : ℚ)^(w/13) ≤ 11/1000 := by
  have split : w = 13 * (w/13) + w%13 := by omega
  have small : (169/168 : ℚ)^13 / (8/7) ≤ 9452/10000 := by norm_num
  have rem : (169/168 : ℚ)^(w%13) ≤ 1074/1000 := by
    calc
      _ ≤ (169/168 : ℚ)^12 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by norm_num
  calc
    _ = ((169/168 : ℚ)^13 / (8/7))^(w/13) * (169/168 : ℚ)^(w%13) := by
      nth_rw 1 [split]
      rw [pow_add, pow_mul, div_pow ((169/168 : ℚ)^13) _ (w/13)]
      ring
    _ ≤ (9452/10000 : ℚ)^82 * (1074/1000) := by
      apply mul_le_mul _ rem (by positivity) (by positivity)
      exact (pow_le_pow_left₀ (by norm_num) small _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    _ ≤ _ := by norm_num

