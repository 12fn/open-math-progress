import Uniform
open Finset Real

namespace Gasket
/-- Controls the residual products both in the probability tilt
and in the constant and linear coefficients of the expansion. -/
lemma tilt_product {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ^ 2 ≤ ∏ i ∈ s, ((1-x i)*exp (x i)) ∧
    ∏ i ∈ s, ((1-x i)*exp (x i)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : x i ≤ 1 := hx i (by simp)
    have a : 0 ≤ 1-x i := by linarith
    have b : 0 ≤ (1-x i)*exp (x i) := mul_nonneg a (exp_pos _).le
    have e : 1-x i^2 ≤ (1-x i)*exp (x i) := by
      linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (x i)) a]
    have f : (1-x i)*exp (x i) ≤ 1 := by
      have z := add_one_le_exp (-x i)
      rw [exp_neg] at z
      have z' := mul_le_mul_of_nonneg_right z (exp_pos (x i)).le
      rw [inv_mul_cancel₀ (exp_pos _).ne'] at z'
      linarith
    obtain ⟨l,u⟩ := ih (fun j hj => hx j (by simp [hj]))
    rw [sum_insert hi,prod_insert hi]
    constructor
    · have p : 0 ≤ ∑ j ∈ s, x j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      linarith only [e,mul_le_mul_of_nonneg_left l b,mul_le_mul_of_nonneg_right f p]
    · simpa using mul_le_mul f u (prod_nonneg fun j hj =>
        mul_nonneg (sub_nonneg.mpr (hx j (by simp [hj]))) (exp_pos _).le) zero_le_one

/-- The mixed-sign edge estimate before taking expectation in y. -/
lemma opposite (x y : ℝ) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1)
    (hp : 0 < 1-x*y) :
    (|x-y|/(1-x*y))^2 ≤ 1 ∧
    (|x-y|/(1-x*y))^2 ≤ x^2+(1-x^2)*(-2*x*y+(1+2*|x|)*y^2) := by
  have h : 0 ≤ (1-x^2)*(1-y^2) :=
    mul_nonneg (by linarith) (by linarith)
  have t : 1 - (|x-y|/(1-x*y))^2 = (1-x^2)*(1-y^2)/(1-x*y)^2 := by
    rw [div_pow,sq_abs]
    field_simp
    ring
  have a : 0 < (1-x*y)^2 := sq_pos_of_pos hp
  constructor
  · linarith only [t,div_nonneg h a.le]
  · have k : 1+2*x*y ≤ 1/(1-x*y)^2 := by
      rw [le_div_iff₀ a]
      linarith only [mul_nonneg (sq_nonneg (x*y)) (show 0 ≤ 3-2*x*y by linarith)]
    have v : x*y ≤ |x| := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      have hy' : |y| ≤ 1 := by nlinarith [sq_abs y]
      simpa using mul_le_mul_of_nonneg_left hy' (abs_nonneg x)
    have p := mul_le_mul_of_nonneg_left k h
    rw [← mul_div_assoc,mul_one] at p
    linarith only [t,p,mul_le_mul_of_nonneg_left v
      (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg y))]

#print axioms tilt_product
#print axioms opposite
end Gasket
