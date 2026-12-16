import Hsingle
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma exp_increment (y : ℝ) : Real.exp y - 1 ≤ y * Real.exp y := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  linarith

lemma tilt_taylor {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Real.exp (b*x) ≤ 1 + b*x + 16*b^2 * Real.exp x := by
  have h1 : x ≤ 4 * Real.exp (x/4) := by linarith [Real.add_one_le_exp (x/4)]
  have h2 : x^2 ≤ 16 * Real.exp (x/2) := by
    have hh := pow_le_pow_left₀ hx h1 2
    rw [mul_pow,pow_two (Real.exp _),← Real.exp_add,show x/4+x/4=x/2 by ring] at hh
    linarith
  have h3 := mul_le_mul h2 (Real.exp_le_exp.mpr (show b*x ≤ x/2 by nlinarith))
    (Real.exp_pos _).le (by positivity)
  rw [mul_assoc,← Real.exp_add,show x/2+x/2=x by ring] at h3
  linarith only [exp_increment (b*x),mul_le_mul_of_nonneg_left (exp_increment (b*x))
    (by positivity : 0 ≤ b*x),mul_le_mul_of_nonneg_left h3 (sq_nonneg b)]

noncomputable def biased (R : ℕ) (b : ℝ) (m q : ℕ) :=
  Real.exp (b / Real.log R * (1 + Real.log ((q-1).gcd m))) / q

lemma bias_bound {X R m : ℕ} {b : ℝ} (hr : 1 ≤ Real.log R) (hb : 0 ≤ b)
    (hb' : b ≤ 1/2) :
    ∑ q ∈ Nat.primesLE X, biased R b m q ≤
      mass (Nat.primesLE X) + b/Real.log R * (mass (Nat.primesLE X) + meanGcd X m) +
      48*b^2 * ∑ q ∈ Nat.primesLE X, tilt (1/Real.log R) ((q-1).gcd m) / q := by
  have h0 : 0 < Real.log R := by linarith
  rw [meanGcd,mass,← sum_add_distrib,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro q _
  let g := (q-1).gcd m
  have hx : 0 ≤ (1+Real.log g) / Real.log R :=
    div_nonneg (add_nonneg zero_le_one (log_nat_nonneg _)) h0.le
  have hh := tilt_taylor hx hb hb'
  rw [add_div,Real.exp_add] at hh
  have he : Real.exp (1/Real.log R) ≤ 3 := by
    exact (Real.exp_le_exp.mpr (div_le_one h0 |>.mpr hr)).trans (by linarith [Real.exp_one_lt_d9])
  have hu := mul_le_mul_of_nonneg_right he (by positivity :
    0 ≤ 16*b^2 * Real.exp (Real.log g / Real.log R))
  unfold biased tilt
  rw [← add_div,← mul_div_assoc,← add_div,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [one_div (Real.log R),inv_mul_eq_div,div_mul_eq_mul_div]
  rw [← add_div] at hh
  simp only [← mul_div_assoc] at hh
  unfold g at hh hu
  linarith only [hh,hu]
#print axioms bias_bound

end OMA.A277312
