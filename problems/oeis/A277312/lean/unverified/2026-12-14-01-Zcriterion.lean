import Zhits
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def primeExcess (X : ℕ) := trueTotal X - modelTotal X

theorem necessary_excess (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∀ᶠ R : ℕ in atTop, Real.log (sizeR R) <
      4*reserve R*primeExcess (sizeR R) := by
  obtain ⟨C,hC⟩ := trueTotal_lower hf
  filter_upwards [model_deficit,sound_level,size_tendsto.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 1,eventually_ge_atTop (2*boostMod^2),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (4*C))]
    with R hm hx hX hr hr' h
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hd : 0 < reserve R := lt_of_lt_of_le one_pos (reserve_ge hr)
  have h1 : 4*reserve R*C < Real.log (sizeR R) := by
    have h2 := mul_le_mul_of_nonneg_right (reserve_upper hr') (Nat.cast_nonneg (α:=ℝ) R)
    have h3 := (pow_le_pow_right₀ hr1 (by decide : 4 ≤ 16)).trans hx
    linarith only [h2,h3,mul_lt_mul_of_pos_left (show 4*C < (R:ℝ) from h) hd]
  rw [primeExcess]
  linarith only [hm,h1,mul_le_mul_of_nonneg_left (hC _ hX) hd.le]

theorem main_of_excess
    (h : ∃ᶠ R : ℕ in atTop, 4*reserve R*primeExcess (sizeR R) ≤ Real.log (sizeR R)) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨_,ha,hb⟩ := (h.and_eventually (necessary_excess hf)).exists
  exact hb.not_ge ha
#print axioms main_of_excess
end OMA.A277312
