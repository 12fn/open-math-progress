import Uniform
import Mathlib.Analysis.InnerProductSpace.Basic

open scoped RealInnerProductSpace
open Real
namespace Gasket
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Section 5. The Hilbert space uses the probability density W / w.
Z, P and H are the full three integrals divided by w. -/
theorem of_norms (C E A B : V) (Z P H n x y z r l : ℝ)
    (a b c d e₀ e₁ e₂ Z₀ T Q : ℝ)
    (c₁ : c < 1) (b₁ : b < 1)
    (lc : 1-c ≤ ‖C‖) (uc : ‖C‖ ≤ 1+c) (ud : ‖E‖ ≤ d) (ua : ‖A‖ ≤ a)
    (lb : 1-b ≤ ‖B‖) (ub : ‖B‖ ≤ 1+b)
    (error₀ : |Z - (‖C‖^2 - ‖E‖^2)| ≤ e₀)
    (error₁ : |P - (⟪A,C⟫ - ⟪B,E⟫)| ≤ e₁)
    (error₂ : |H - (‖A‖^2 - ‖B‖^2)| ≤ e₂)
    (margin : a^2 + e₂ < (1-b)^2)
    (base₀ : 0 < Z₀) (base₁ : Z₀ ≤ (1-c)^2 - d^2 - e₀)
    (t₀ : 0 ≤ T) (t₁ : (1+c)*a + d*(1+b) + e₁ ≤ T*Z₀)
    (q₀ : 0 ≤ Q) (q₁ : (1+b+T*d)^2 + e₂ + 2*T*e₁ + T^2*e₀ ≤ Q*Z₀)
    (hl : 0 < l) (hr : 0 < r-l*T)
    (gaptest : n^2*l^2*Q < (r-l*T)^2)
    (ey : y = x*(r+l*(P/Z))) (ez : z = x*(r^2+2*r*l*(P/Z)+l^2*(H/Z))) :
    PairEstimate n x y z := by
  have leZ : Z₀ ≤ Z := by
    linarith only [base₁,(abs_sub_le_iff.mp error₀).2,
      pow_le_pow_left₀ (sub_nonneg.mpr c₁.le) lc 2, pow_le_pow_left₀ (norm_nonneg E) ud 2]
  have hZ := base₀.trans_le leZ
  have neg : H < 0 := by
    linarith only [margin,(abs_sub_le_iff.mp error₂).1,
      pow_le_pow_left₀ (sub_nonneg.mpr b₁.le) lb 2, pow_le_pow_left₀ (norm_nonneg A) ua 2]
  let t := P/Z
  have leT : |t| ≤ T := by
    unfold t
    rw [abs_div,abs_of_pos hZ,div_le_iff₀ hZ]
    apply le_trans _ (t₁.trans (mul_le_mul_of_nonneg_left leZ t₀))
    have ac := (abs_real_inner_le_norm A C).trans
      (mul_le_mul ua uc (norm_nonneg C) ((norm_nonneg A).trans ua))
    have be := (abs_real_inner_le_norm B E).trans
      (mul_le_mul ub ud (norm_nonneg E) ((norm_nonneg B).trans ub))
    rw [abs_le] at ac be error₁ ⊢
    constructor <;> linarith only [ac,be,error₁]
  refine ⟨r,l,t,H/Z,Q,hl,div_neg_of_neg_of_pos neg hZ,?_,?_,ey,ez⟩
  · have mat : ‖B - t • E‖^2 - ‖A - t • C‖^2 =
        -(‖A‖^2 - ‖B‖^2) + 2*t*(⟪A,C⟫ - ⟪B,E⟫) - t^2*(‖C‖^2 - ‖E‖^2) := by
      simp only [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
        mul_pow,sq_abs]
      ring
    have up : ‖B - t • E‖^2 ≤ (1+b+T*d)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply (norm_sub_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add ub (mul_le_mul leT ud (norm_nonneg _) t₀)
    have err : t * (P - (⟪A,C⟫ - ⟪B,E⟫)) ≤ T*e₁ := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_mul leT error₁ (abs_nonneg _) t₀
    have err' : t^2 * ((‖C‖^2 - ‖E‖^2)-Z) ≤ T^2*e₀ := by
      have tt := pow_le_pow_left₀ (abs_nonneg t) leT 2
      rw [sq_abs] at tt
      exact (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp error₀).2 (sq_nonneg t)).trans
        (mul_le_mul_of_nonneg_right tt ((abs_nonneg _).trans error₀))
    have alg : (t^2 - H/Z)*Z = -H + 2*t*P - t^2*Z := by
      unfold t
      field_simp
      ring
    apply le_of_mul_le_mul_right _ hZ
    rw [alg]
    apply le_trans _ (q₁.trans (mul_le_mul_of_nonneg_left leZ q₀))
    linarith only [mat,up,err,err',(abs_sub_le_iff.mp error₂).2,sq_nonneg ‖A - t • C‖]
  · apply gaptest.trans_le
    apply pow_le_pow_left₀ hr.le
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp leT).1 hl.le]

#print axioms of_norms
end Gasket
