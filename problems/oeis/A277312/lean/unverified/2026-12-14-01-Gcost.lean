import Gprod
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open OMA.TotientPrimePairs

noncomputable def tiltR (R : ℕ) : ℝ := 1 / (100 * Real.log R)

lemma tilt_small {R : ℕ} (hR : 1 < R) (m : ℕ) :
    ∑ l ∈ m.primeFactors with l ≤ R^10, (tilt (tiltR R) l - 1) / l ≤ 1 := by
  have hr : (1:ℝ) < R := by exact_mod_cast hR
  have ht := Real.log_pos hr
  have hp : 0 < tiltR R := by unfold tiltR; positivity
  have he : tiltR R * Real.log ((R^10:ℕ):ℝ) = 1/10 := by
    rw [Nat.cast_pow,Real.log_pow,tiltR]
    norm_num
    field_simp
    <;> ring
  calc
    _ ≤ ∑ l ∈ m.primeFactors with l ≤ R^10, 2 * tiltR R * (Real.log l / l) := by
      apply sum_le_sum
      intro l hl
      obtain ⟨hl,hle⟩ := mem_filter.mp hl
      have h1 := (Nat.prime_of_mem_primeFactors hl).pos
      have h0 := Real.log_nonneg (show (1:ℝ) ≤ l by exact_mod_cast h1)
      have hu := Real.log_le_log (by positivity) (show (l:ℝ) ≤ ((R^10:ℕ):ℝ) by exact_mod_cast hle)
      rw [← mul_div_assoc, mul_assoc]
      exact div_le_div_of_nonneg_right (exp_sub_one_le_two_mul (mul_nonneg hp.le h0)
        (by linarith [mul_le_mul_of_nonneg_left hu hp.le])) (by positivity)
    _ ≤ 2 * tiltR R * (∑ l ∈ Nat.primesLE (R^10), Real.log l / l) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (by positivity)
      · intro l hl
        obtain ⟨h,h'⟩ := mem_filter.mp hl
        exact Nat.mem_primesLE.mpr ⟨h',Nat.prime_of_mem_primeFactors h⟩
      · intro l hl _
        have hh := (Nat.mem_primesLE.mp hl).2.pos
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hh)) (by positivity)
    _ ≤ 2 * tiltR R * (2*Real.log ((R^10:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_log_prime_div_le _) (by positivity)
    _ ≤ 1 := by linarith

lemma tilt_large {t : ℝ} (ht : t ≤ 1/10) {l b n j : ℕ} (hb : 0 < b)
    (hle : b^n ≤ l) (hj : 10*j ≤ 9*n) :
    (tilt t l - 1) / l ≤ 1 / (b:ℝ)^j := by
  have h0 : 0 < l := lt_of_lt_of_le (by positivity) hle
  have hu := Real.log_le_log (by positivity) (show (b:ℝ)^n ≤ (l:ℝ) by exact_mod_cast hle)
  rw [Real.log_pow] at hu
  have hx : (10:ℝ)*j ≤ 9*n := by exact_mod_cast hj
  have hl := Real.log_nonneg (show (1:ℝ) ≤ l by exact_mod_cast h0)
  have hy := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)
  refine (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity : (0:ℝ) ≤ l)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,tilt,
    ← Real.exp_log (show 0 < (b:ℝ)^j by positivity),← Real.exp_add,
    ← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
  nlinarith
#print axioms tilt_large

end OMA.A277312
