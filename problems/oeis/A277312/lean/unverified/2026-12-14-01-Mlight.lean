import Mmass
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma cap_saving : ∀ᶠ R : ℕ in atTop,
    25600 * (R:ℝ)^2 * Dcap R ≤ Real.exp 5 / (R:ℝ)^10 * Real.log (sizeR R) := by
  filter_upwards [eventually_ge_atTop 1,log_error (c:=1/10) (by norm_num)
    (Real.log 25600)] with R hr he
  have hx := lt_of_lt_of_le (by positivity) (log_size_low R)
  have hl := le_logScale R
  unfold Dcap
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp,Real.log_exp]
  push_cast
  unfold logScale at *
  linarith only [he,hl,Real.log_nonneg (show (1:ℝ) ≤ 25600 by norm_num),log_nat_nonneg R]

lemma balanced_light (z : ℕ → ℕ → ℝ) :
    Light fun R Y => anyCover Y (levelR R) (balancedRows R Y (z R Y)) := by
  classical
  apply cover_light (A:=fun R Y => balancedRows R Y (z R Y))
    (fun _ _ => filter_subset _ _) saving_ten
  filter_upwards [eventually_ge_atTop 1,loglog_upper,
    log_size_top.eventually (eventually_ge_atTop 1),cap_saving] with R hr hu hx hs Y hy
  refine le_trans ?_ hs
  apply le_of_mul_le_mul_right _ (by linarith : 0 < Real.log (sizeR R)/128)
  refine (balanced_mass_aux hr hu hx hy _).trans ?_
  have hd : 0 < Dcap R := Real.exp_pos _
  have hh := mul_le_mul_of_nonneg_right
    (show 1+Real.log (sizeR R) ≤ 2*Real.log (sizeR R) by linarith)
    (show 0 ≤ Dcap R * (100 * (R:ℝ)^2) by positivity)
  exact hh.trans_eq (by ring)

noncomputable def tinyOutputs (R Y : ℕ) := range ⌊(Y:ℝ) / Real.exp (20*R)⌋₊

lemma tinyOutputs_light : Light tinyOutputs := by
  intro C hc
  filter_upwards [light_factor hc] with R hf Y _ _
  rw [tinyOutputs,card_range]
  have hi := Nat.floor_le (show 0 ≤ (Y:ℝ) / Real.exp (20*R) by positivity)
  rw [le_div_iff₀ (by positivity),mul_comm] at hi
  have hl : (10:ℝ)*R ≤ 20*R := by linarith [Nat.cast_nonneg (α:=ℝ) R]
  exact (mul_le_mul_of_nonneg_right (hf.trans (Real.exp_le_exp.mpr hl)) (Nat.cast_nonneg _)).trans hi
#print axioms balanced_light
#print axioms tinyOutputs_light
end OMA.A277312
