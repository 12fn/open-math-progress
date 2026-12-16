import Vrow
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma jump_pos (R : ℕ) : 0 < jump R := by unfold jump; positivity
lemma repeatCount_pos (R : ℕ) : 0 < repeatCount R := by unfold repeatCount; positivity

lemma jump_budget {R Y : ℕ} (hr : 1 ≤ R) (hy : Y ≤ sizeR R)
    (hx : 1 ≤ Real.log (sizeR R)) (hu : logScale R ≤ 5*R) (h0 : 1 ≤ Y) :
    Real.exp (10*R)*repeatCount R*(1+Real.log Y)^2 ≤ (jump R:ℝ) := by
  have h1 : 0 < 1+Real.log Y := by linarith [log_nat_nonneg Y]
  have hh := Real.log_le_log (by positivity : (0:ℝ) < Y) (Nat.cast_le.mpr hy)
  have he := (Real.log_le_log h1 (add_le_add_right hh 1)).trans (log_add_le hx)
  change _ ≤ 1+logScale R at he
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  unfold repeatCount jump
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Nat.cast_pow,Nat.cast_pow,
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_exp]
  push_cast
  nlinarith only [hr',hu,he,Real.log_two_gt_d9]

lemma runOut_light (P : ℕ → ℕ → Prop) : Light (runOut P) := by
  intro C hc
  filter_upwards [light_factor hc,loglog_upper,
    log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with R hf hu hx hr Y hY hy
  have h0 : 1 ≤ Y := by have := level_ge R; have := block_lower hr; omega
  have he := jump_budget hr hy hx hu h0
  have ht := runOut_sum P R Y
  refine (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans ?_
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (jump_pos R) : (0:ℝ) < jump R)
  linarith only [mul_le_mul_of_nonneg_left ht (Real.exp_pos (10*R)).le,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) Y)]
#print axioms runOut_light
end OMA.A277312
