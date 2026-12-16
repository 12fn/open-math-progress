import ABprice
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open OMA.TotientPrimePairs

noncomputable def correlation (X : ℕ) :=
  ∑ k ∈ cyclicInputs X, (vonMangoldt (gapPrime k) - ratio (carmichael k)) / (k:ℝ)

lemma correlation_eq (X : ℕ) : correlation X = mangoldtTotal X - modelTotal X := by
  simp only [correlation,sub_div,sum_sub_distrib,mangoldtTotal,mangoldtWeight,modelTotal]

theorem correlation_lower (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∀ᶠ R : ℕ in atTop, Real.log (sizeR R) < 4*scalePrice R*correlation (sizeR R) := by
  obtain ⟨C,hC⟩ := mangoldtTotal_lower hf
  filter_upwards [model_strict,price_bounds,bias_gap (2*C),blockUnit_small,
    size_tendsto.eventually (eventually_ge_atTop 4)] with R hm hd hc hu hx
  have hd0 : 0 < scalePrice R := lt_of_lt_of_le one_pos hd.1
  rw [correlation_eq]
  linarith only [hm,hc,hu,mul_le_mul_of_nonneg_left (hC R hx) hd0.le]

theorem main_of_correlation
    (h : ∃ᶠ R : ℕ in atTop, 4*scalePrice R*correlation (sizeR R) ≤ Real.log (sizeR R)) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨_,ha,hb⟩ := (h.and_eventually (correlation_lower hf)).exists
  exact ha.not_gt hb
#print axioms main_of_correlation

end OMA.A277312
