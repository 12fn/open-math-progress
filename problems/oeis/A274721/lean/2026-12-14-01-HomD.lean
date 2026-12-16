import HomC
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def slope (n : ℕ) (c : GaussianInt) := ι J^n - beta c * ι (star J)^n

theorem slope_ne (hc : Short n c) : slope n c ≠ 0 := by
  intro e
  have he : beta c = α^n := by
    rw [α,div_pow,eq_div_iff (pow_ne_zero _ pibar_ne)]
    exact (sub_eq_zero.mp e).symm
  have hf := dist_eq hc
  simp [he] at hf

theorem centered_expansion (hc : Short n c) (hd : P.natDegree ≤ d) :
    (transformed n d c P).map ι =
      binary (taylor (beta c) (P.map ι)) d (C (slope n c)*X)
        (C (ι c) + C (ι (star J) ^ n) * X) := by
  rw [map_transformed,binary_taylor (natDegree_map_le.trans hd) _ _ (shift_nonzero hc) (beta c)]
  have e : beta c * ι c = ι (star c) := by
    rw [beta,div_mul_cancel₀]
    exact (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  congr 1
  rw [slope,map_sub,map_mul,← e,map_mul]
  ring

theorem order_zero (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) (h : ℕ) (hh : h < m) :
    (taylor (beta c) (P.map ι)).coeff h = 0 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have e := congrArg ι ((hw h hh).zero hc hn hd)
    rw [map_zero,← coeff_map,centered_expansion hc hd,
      coeff_binary_initial _ _ _ _ (by omega : h ≤ d)
        (fun j hj => ih j hj (hj.trans hh))] at e
    have hne := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
      (pow_ne_zero _ hne))).resolve_right (pow_ne_zero _ (slope_ne hc))

theorem order_dvd (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) :
    (X - C (beta c)) ^ m ∣ (P.map ι) := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  exact order_zero hc hn hd hm hw

theorem order_integral (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) (hh : h < m) :
    integralEval (hasseDeriv h P) (d-h) c = 0 := by
  have e := order_zero hc hn hd hm hw h hh
  rw [taylor_coeff,← hasse_map] at e
  have hne := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  have hd' := (natDegree_hasseDeriv_le P h).trans (Nat.sub_le_sub_right hd h)
  apply GaussianInt.toComplex_injective
  change ι _ = ι _
  rw [map_integralEval ι hd' hne,← beta,e,zero_mul,map_zero]

end
end OMA.A274721.Interpolation.SmallPoly
