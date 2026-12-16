import SmallPolyA
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def binary {R : Type*} [CommRing R] (Q : R[X]) (d : ℕ) (u v : R[X]) :=
  ∑ i ∈ Finset.range (d+1), C (Q.coeff i) * u^i * v^(d-i)

theorem eval_binary {Q u v : ℂ[X]} (hd : Q.natDegree ≤ d) {x : ℂ} (hx : v.eval x ≠ 0) :
    (binary Q d u v).eval x = Q.eval (u.eval x / v.eval x) * v.eval x ^ d := by
  rw [binary,eval_finsetSum,eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_mul,eval_mul,eval_C,eval_pow,eval_pow,div_pow]
  conv_rhs => arg 2; rw [← Nat.add_sub_of_le hi',pow_add]
  field_simp

theorem binary_taylor {Q : ℂ[X]} (hd : Q.natDegree ≤ d) (u v : ℂ[X])
    (hv : v ≠ 0) (a : ℂ) :
    binary Q d u v = binary (taylor a Q) d (u-C a*v) v := by
  apply mul_right_cancel₀ hv
  apply Polynomial.funext
  intro x
  rw [eval_mul,eval_mul]
  by_cases hx : v.eval x = 0
  · simp [hx]
  have hd' : (taylor a Q).natDegree ≤ d := by rwa [natDegree_taylor]
  rw [eval_binary hd hx,eval_binary hd' hx,taylor_eval,eval_sub,eval_mul,eval_C,sub_div,
    mul_div_cancel_right₀ _ hx,sub_add_cancel]

theorem coeff_affine {R : Type*} [CommRing R] (a b : R) (d h : ℕ) :
    ((C a + C b * X)^d).coeff h = a^(d-h) * ↑(d.choose h) * b^h := by
  rw [← coeff_X_add_C_pow,← comp_C_mul_X_coeff,pow_comp,add_comp,X_comp,C_comp,add_comm]

theorem coeff_binary_const (Q : ℂ[X]) (a b z : ℂ) (d h : ℕ) :
    (binary Q d (C z) (C a + C b * X)).coeff h =
      ∑ i ∈ Finset.range (d+1), Q.coeff i * z^i *
        (a^(d-i-h) * ↑((d-i).choose h) * b^h) := by
  rw [binary,finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_pow,← C_mul,coeff_C_mul,coeff_affine]

def transformed (n d : ℕ) (c : GaussianInt) (P : GaussianInt[X]) : GaussianInt[X] :=
  binary P d (C (star c) + C (J^n) * X) (C c + C ((star J)^n) * X)

theorem map_transformed (n d : ℕ) (c : GaussianInt) (P : GaussianInt[X]) :
    (transformed n d c P).map ι =
      binary (P.map ι) d (C (ι (star c)) + C (ι J ^ n) * X)
        (C (ι c) + C (ι (star J) ^ n) * X) := by
  simp [transformed,binary,Polynomial.map_sum]

end
end OMA.A274721.Interpolation.SmallPoly
