import Lweights
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma tag_estimates : ∀ᶠ R : ℕ in atTop, ∀ Y : ℕ, 1 ≤ Y → Y ≤ sizeR R →
    (∑ u ∈ Icc 1 Y, (u:ℝ)⁻¹) ≤ Real.exp (4*R) ∧
    (∑ a ∈ roomTags R Y, tagWeight Y a) ≤ Real.exp (5*R) ∧
    (∑ a ∈ roomTags R Y, invTag a) ≤ Real.exp (-56*R) := by
  filter_upwards [log_size_upper, W_linear,
    log_error (c:=1) one_pos (Real.log (14*Real.exp 14)), eventually_ge_atTop 10]
    with R hs hw he hr Y hY hy
  have hr' : (10:ℝ) ≤ R := by exact_mod_cast hr
  have h1 : 1 + Real.log Y ≤ Real.exp (4*R) := by
    have h2 : (1:ℝ) ≤ 2^(5*R) := one_le_pow₀ (by norm_num)
    have hl := (Real.log_le_log (by positivity : 0 < (Y:ℝ)) (Nat.cast_le.mpr hy)).trans hs
    refine (add_le_add_right hl 1).trans ?_
    rw [← Real.log_le_iff_le_exp (by positivity)]
    refine (log_add_le h2).trans ?_
    rw [Real.log_pow]
    push_cast
    nlinarith [Real.log_two_lt_d9]
  refine ⟨(inv_interval _).trans h1,?_,?_⟩
  · have hw' : W Y ≤ Real.exp R := by
      refine ((W_mono hY hy).trans hw).trans ?_
      rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity)]
      linarith [log_nat_nonneg R]
    refine (member_sum R Y hY).trans ((mul_le_mul hw' h1 (by positivity) (by positivity)).trans ?_)
    rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    ring
  · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(100*R))
    refine (tag_sum R Y).trans ((pow_le_pow_left₀ (by positivity) h1 3).trans ?_)
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_pow,Real.log_pow,Real.log_exp,Real.log_exp]
    push_cast
    nlinarith [Real.log_two_gt_d9]
#print axioms tag_estimates
end OMA.A277312
