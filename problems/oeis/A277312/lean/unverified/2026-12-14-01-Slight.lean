import Ssum
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma boxes_budget {R Y : ℕ} (hr : 20 ≤ R) (hc : (R:ℝ)^3 ≤ Real.log Y)
    (hy : Y ≤ sizeR R) (hx : 1 ≤ Real.log (sizeR R)) (hu : logScale R ≤ 5*R)
    (h0 : 1 ≤ Y) :
    Real.exp (10*R)*Real.exp (6 * Real.log Y/R)^4 * 5 * (1+Real.log Y)^2 ≤
      meetThreshold R Y := by
  have h1 : 0 < 1+Real.log Y := by linarith [log_nat_nonneg Y]
  have hh := Real.log_le_log (by positivity : (0:ℝ) < Y) (Nat.cast_le.mpr hy)
  have he := (Real.log_le_log h1 (add_le_add_right hh 1)).trans (log_add_le hx)
  change _ ≤ 1+logScale R at he
  have hr' : (20:ℝ) ≤ R := by exact_mod_cast hr
  have hg : (R:ℝ)^2 ≤ Real.log Y/R := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hc]
  unfold meetThreshold
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp,Real.log_exp]
  push_cast
  simp only [mul_div_assoc]
  nlinarith only [he,hu,hr',hg,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]

lemma boxOut_light : Light boxOut := by
  intro C hc
  filter_upwards [light_factor hc,scale_cube,loglog_upper,
    log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 20]
    with R hf hh hu hx hr Y hY hy
  have hr0 : 1 ≤ R := by omega
  have h0 : 1 ≤ Y := by have := level_ge R; have := block_lower hr0; omega
  have he := boxes_budget hr (hh Y hY) hy hx hu h0
  have ht := boxOut_sum hr0 hY
  refine (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < meetThreshold R Y from Real.exp_pos _)
  linarith only [mul_le_mul_of_nonneg_left ht (Real.exp_pos (10*R)).le,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) Y)]
#print axioms boxOut_light
end OMA.A277312
