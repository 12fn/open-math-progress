import Pcount
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma scale_cube : ∀ᶠ R : ℕ in atTop, ∀ Y : ℕ, sizeR (R-1) ≤ Y →
    (R:ℝ)^3 ≤ Real.log Y := by
  filter_upwards [size_tendsto.eventually (W_eventual 3 (by norm_num : (0:ℝ)<32)),
    eventually_ge_atTop 1] with R hw hr Y hy
  have he : (R:ℝ) ≤ W (sizeR R) := le_trans (by exact_mod_cast
    (show R ≤ exponentR R by unfold exponentR; omega)) (exponent_le_W R)
  have h0 : 0 < sizeR (R-1) := by have := block_lower hr; have := level_ge R; omega
  have hh := Real.log_le_log (Nat.cast_pos.mpr h0 : (0:ℝ) < sizeR (R-1)) (Nat.cast_le.mpr hy)
  linarith only [adjacent_log hr,hh,hw,pow_le_pow_left₀ (Nat.cast_nonneg _) he 3]

lemma shared_budget {R Y : ℕ} (hr : 20 ≤ R) (hc : (R:ℝ)^3 ≤ Real.log Y)
    (hy : Y ≤ sizeR R) (hx : 1 ≤ Real.log (sizeR R)) (hu : logScale R ≤ 5*R)
    (h0 : 1 ≤ Y) :
    Real.exp (10*R)*(1+Real.log Y)^2 *
      ((peers R:ℝ)^2 * Real.exp (6 * Real.log Y/R)) ≤ Real.exp (20 * Real.log Y/R) := by
  have hp := peers_pos R
  have h1 : 0 < 1+Real.log Y := by linarith [log_nat_nonneg Y]
  have hh := Real.log_le_log (by positivity : (0:ℝ) < Y) (Nat.cast_le.mpr hy)
  have he := (Real.log_le_log h1 (add_le_add_right hh 1)).trans (log_add_le hx)
  change _ ≤ 1+logScale R at he
  have hr' : (20:ℝ) ≤ R := by exact_mod_cast hr
  have hg : (R:ℝ)^2 ≤ Real.log Y/R := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hc]
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp,Real.log_exp]
  push_cast
  simp only [mul_div_assoc]
  nlinarith only [he,hu,hr',hg,(log_peers hr).2]

lemma sharedOut_light : Light sharedOut := by
  intro C hc
  filter_upwards [light_factor hc,scale_cube,loglog_upper,
    log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 20]
    with R hf hh hu hx hr Y hY hy
  have hr0 : 1 ≤ R := by omega
  have h0 : 1 ≤ Y := by have := level_ge R; have := block_lower hr0; omega
  have he := shared_budget hr (hh Y hY) hy hx hu h0
  have ht := shortPairs_count R Y
  refine (mul_le_mul hf (sharedOut_count hr0 hY) (by positivity) (Real.exp_pos _).le).trans ?_
  apply le_of_mul_le_mul_right _ (Real.exp_pos (20 * Real.log Y/R))
  have hb := mul_le_mul_of_nonneg_left ht (show 0 ≤ Real.exp (10*R) *
    ((peers R:ℝ)^2 * Real.exp (6 * Real.log Y/R)) by positivity)
  linarith only [hb,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) Y)]
#print axioms sharedOut_light
end OMA.A277312
