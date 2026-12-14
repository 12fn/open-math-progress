import Mathlib
namespace A264946Proof
open PowerSeries
noncomputable section

private abbrev PS := PowerSeries ℝ
noncomputable def negLogSeries : PS := mk (fun n => (n:ℝ)⁻¹)

lemma negLogSeries_constant : constantCoeff negLogSeries = 0 := by
  simp [negLogSeries, ← coeff_zero_eq_constantCoeff_apply]

lemma negLogSeries_derivative : (1-X) * derivative ℝ negLogSeries = 1 := by
  rw [sub_mul, one_mul]
  ext n
  cases n with
  | zero =>
    simp only [map_sub, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, map_one, sub_zero]
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [coeff_derivative, negLogSeries]
  | succ n =>
    simp only [map_sub, coeff_succ_X_mul, coeff_derivative, negLogSeries, coeff_mk,
      coeff_one, Nat.succ_ne_zero, if_false]
    have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
    have hn2 : (n:ℝ)+1+1 ≠ 0 := by positivity
    simp [hn1, hn2]

lemma negLog_subst_derivative (q : PS) (hq : constantCoeff q = 0) :
    (1-q) * derivative ℝ (negLogSeries.subst q) = derivative ℝ q := by
  have hq' : HasSubst q := HasSubst.of_constantCoeff_zero hq
  have hh := congrArg (substAlgHom hq') negLogSeries_derivative
  simp only [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at hh
  rw [derivative_subst hq', ← mul_assoc, hh, one_mul]

lemma linear_negLog_derivative (a : ℝ) :
    (1-C a*X) * derivative ℝ (negLogSeries.subst (C a*X)) = C a := by
  have h := negLog_subst_derivative (C a*X) (by simp)
  simpa using h

lemma series_ne_zero_of_constant_one {f : PS} (h : constantCoeff f = 1) : f ≠ 0 := by
  intro he
  rw [he, map_zero] at h
  norm_num at h

lemma negLog_alpha (q : PS) (hq0 : constantCoeff q = 0)
    (hq : q*(1-2*X)^3 = 27*X^2) :
    negLogSeries.subst q = negLogSeries.subst (8*X) +
      2*negLogSeries.subst (-X) - 3*negLogSeries.subst (2*X) := by
  have hd := negLog_subst_derivative q hq0
  have he := congrArg (derivative ℝ) hq
  have hd2 : derivative ℝ (2:PS) = 0 := (derivative ℝ).map_natCast 2
  have hd3 : derivative ℝ (3:PS) = 0 := (derivative ℝ).map_natCast 3
  have hd27 : derivative ℝ (27:PS) = 0 := (derivative ℝ).map_natCast 27
  simp [derivative_pow, Derivation.leibniz, hd2, hd27] at he
  have hf : (1-q)*(1-2*X)^3 = (1-8*X)*(1+X)^2 := by
    linear_combination -hq
  have hn1 : (1+X : PS) ≠ 0 := series_ne_zero_of_constant_one (by simp)
  have hnT : ((1-8*X)*(1+X)*(1-2*X) : PS) ≠ 0 :=
    series_ne_zero_of_constant_one (by simp)
  have hder : derivative ℝ (negLogSeries.subst q) * ((1-8*X)*(1+X)*(1-2*X)) = 54*X := by
    apply mul_right_cancel₀ hn1
    linear_combination (1-2*X)^4*hd + (1-2*X)*he + 6*hq -
      derivative ℝ (negLogSeries.subst q)*(1-2*X)*hf
  have h8 := linear_negLog_derivative 8
  have hm := linear_negLog_derivative (-1)
  have h2 := linear_negLog_derivative 2
  have hc8 : C (8:ℝ) = (8:PS) := map_natCast _ 8
  have hc2 : C (2:ℝ) = (2:PS) := map_natCast _ 2
  rw [hc8] at h8
  rw [hc2] at h2
  norm_num at hm
  have hright : derivative ℝ (negLogSeries.subst (8*X) +
      2*negLogSeries.subst (-X) - 3*negLogSeries.subst (2*X)) *
      ((1-8*X)*(1+X)*(1-2*X)) = 54*X := by
    simp [Derivation.leibniz, hd2, hd3]
    linear_combination (1+X)*(1-2*X)*h8 + 2*(1-8*X)*(1-2*X)*hm -
      3*(1-8*X)*(1+X)*h2
  apply derivative.ext (mul_right_cancel₀ hnT (hder.trans hright.symm))
  have hc : ∀ q : PS, constantCoeff q = 0 → constantCoeff (negLogSeries.subst q) = 0 := by
    intro q hq
    exact constantCoeff_subst_eq_zero hq negLogSeries negLogSeries_constant
  simp [hc q hq0, hc (8*X) (by simp), hc (-X) (by simp), hc (2*X) (by simp)]
end
end A264946Proof
