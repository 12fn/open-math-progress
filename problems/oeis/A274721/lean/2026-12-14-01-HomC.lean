import HomB
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

theorem bound_transform (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d) (h : ℕ) :
    ‖ι ((transformed n d c P).coeff h)‖ * ((Real.sqrt 17)^n)^d ≤
      orderWeight n d h (taylor (α^n) (P.map ι)) := by
  rw [← coeff_map,shifted_expansion hc hd,coeff_binary_const]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  rw [Finset.sum_mul,orderWeight]
  apply Finset.sum_le_sum
  intro i hi
  have hy := length_bound hc hn
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq] at hy
  simp only [norm_mul,norm_pow,Complex.norm_natCast,length_star,length_eq]
  exact scaled (offset_length hc) hy (norm_nonneg _) (norm_nonneg _) (by positivity)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

def Tight (n d : ℕ) (P : GaussianInt[X]) (h : ℕ) : Prop :=
  orderWeight n d h (taylor (α^n) (P.map ι)) < ((Real.sqrt 17)^n)^d

theorem Tight.zero (hw : Tight n d P h) (hc : Short n c) (hn : 1 < n)
    (hd : P.natDegree ≤ d) : (transformed n d c P).coeff h = 0 := by
  by_contra hne
  have hl := mag_lb hne
  change 1 ≤ ‖ι _‖ at hl
  exact hw.not_ge ((le_mul_of_one_le_left (by positivity) hl).trans
    (bound_transform hc hn hd h))

theorem Tight.basic (hw : Tight n d P 0) :
    size n d P < (Real.sqrt 17 ^ n)^d := by
  simpa [Tight,size,weight,orderWeight] using hw

theorem coeff_binary_initial (Q : ℂ[X]) (a b z : ℂ) (hh : h ≤ d)
    (hv : ∀ j < h, Q.coeff j = 0) :
    (binary Q d (C z * X) (C a + C b * X)).coeff h =
      Q.coeff h * z^h * a^(d-h) := by
  rw [binary,finsetSum_coeff,Finset.sum_eq_single_of_mem h
    (Finset.mem_range.mpr (by omega : h < d+1))]
  · rw [mul_pow,mul_assoc (C (Q.coeff h)),mul_assoc,← C_pow,
      coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
      coeff_zero_eq_eval_zero]
    simp [mul_assoc]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj' | hj'
    · simp [hv j hj']
    · rw [mul_pow,mul_assoc (C (Q.coeff j)),mul_assoc,← C_pow,
        coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega)]
      simp

end
end OMA.A274721.Interpolation.SmallPoly
