import AAmany
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


theorem model_strict :
    ∀ᶠ R : ℕ in atTop,
      2*scalePrice R*modelTotal (sizeR R) + Real.log (sizeR R) ≤
        2*scalePrice R*Real.log (sizeR R) := by
  filter_upwards [packed_many,price_bounds,sound_level,log_size_upper,eventually_ge_atTop 200,
    eventually_ge_atTop (2*boostMod^2)] with R hp hd hh hx hr hr'
  have hr1 : 1 ≤ R := by omega
  obtain ⟨hw,ht⟩ := cap_budget hr hr' hh
  have hl := log_nat_nonneg (smoothCap R)
  have h1 := mul_le_mul_of_nonneg_left hd.2 (by norm_num : (0:ℝ)≤80)
  have h2 := mul_le_mul_of_nonneg_left hd.2 (by norm_num : (0:ℝ)≤4)
  exact deficit_calc hd.1 (by positivity) (log_nat_nonneg _)
    ((mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hw)
    ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans ht)
    (pack_le hr1 (smoothCap_pos R) hx) hp

lemma bias_gap (C : ℝ) :
    ∀ᶠ R : ℕ in atTop, 4*scalePrice R*C < Real.log (sizeR R) := by
  filter_upwards [price_bounds,sound_level,eventually_ge_atTop 1,
    eventually_ge_atTop (2*boostMod^2),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (4*C))]
    with R hd hx hr hr' h
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hd0 : 0 < scalePrice R := lt_of_lt_of_le one_pos hd.1
  have h2 := mul_le_mul_of_nonneg_right (hd.2.trans (reserve_upper hr'))
    (Nat.cast_nonneg (α:=ℝ) R)
  have h3 := (pow_le_pow_right₀ hr1 (by decide : 4 ≤ 16)).trans hx
  linarith only [h2,h3,mul_lt_mul_of_pos_left (show 4*C < (R:ℝ) from h) hd0]

theorem main_of_bias
    (h : ∃ᶠ R : ℕ in atTop, 4*scalePrice R*primeExcess (sizeR R) ≤ Real.log (sizeR R)) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨C,hC⟩ := trueTotal_lower hf
  obtain ⟨R,ha,hm,hd,h1,hX⟩ := (h.and_eventually (model_strict.and (price_bounds.and
    ((bias_gap C).and (size_tendsto.eventually (eventually_ge_atTop 4)))))).exists
  rw [primeExcess] at ha
  have hd0 : 0 < scalePrice R := lt_of_lt_of_le one_pos hd.1
  linarith only [ha,hm,h1,mul_le_mul_of_nonneg_left (hC _ hX) hd0.le]
#print axioms main_of_bias
end OMA.A277312
