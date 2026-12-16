import HomA
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def offset (n : ℕ) (c : GaussianInt) := ι (star c) - α^n * ι c

theorem offset_length (hc : Short n c) :
    ‖offset n c‖ * (Real.sqrt 17)^n = 2 := by
  have e : offset n c = (beta c - α^n) * ι c := by
    rw [offset,beta,sub_mul,div_mul_cancel₀]
    exact (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  have h := dist_eq hc
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq,mul_comm ((Real.sqrt 17)^n)] at h
  rwa [e,norm_mul,mul_assoc]

theorem shift_nonzero (hc : Short n c) :
    C (ι c) + C (ι (star J) ^ n) * X ≠ 0 := by
  intro e
  have he := congrArg (Polynomial.eval (0 : ℂ)) e
  simp only [eval_add,eval_C,eval_mul,eval_X,mul_zero,add_zero,eval_zero] at he
  exact ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)) he

theorem shifted_expansion (hc : Short n c) (hd : P.natDegree ≤ d) :
    (transformed n d c P).map ι =
      binary (taylor (α^n) (P.map ι)) d (C (offset n c))
        (C (ι c) + C (ι (star J) ^ n) * X) := by
  rw [map_transformed,binary_taylor (natDegree_map_le.trans hd) _ _ (shift_nonzero hc) (α^n)]
  have e : α^n * ι (star J)^n = ι J ^ n := by
    rw [α,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ pibar_ne)]
  rw [offset,map_sub,map_mul,← e,map_mul]
  congr 1
  ring

def orderWeight (n d h : ℕ) (Q : ℂ[X]) :=
  ∑ i ∈ Finset.range (d+1), ‖Q.coeff i‖ * 2^i *
    ((5:ℝ)^n)^(d-i-h) * ((d-i).choose h : ℝ) * ((Real.sqrt 17)^n)^(2*h)

theorem scaled {L R x y u : ℝ} {i : ℕ} (hx : x * L = 2) (hy : L * y ≤ R)
    (hu : 0 ≤ u) (hy' : 0 ≤ y) (hl : 0 ≤ L) (hi : i ≤ d) :
    u * x^i * (y^(d-i-h) * ((d-i).choose h : ℝ) * L^h) * L^d ≤
    u * 2^i * R^(d-i-h) * ((d-i).choose h : ℝ) * L^(2*h) := by
  by_cases hh : h ≤ d-i
  · calc
      _ = u * (x*L)^i * (L*y)^(d-i-h) * ((d-i).choose h : ℝ) * L^(2*h) := by
        conv_lhs => arg 2; rw [show d = i+(d-i-h)+h by omega,pow_add,pow_add]
        rw [mul_pow,mul_pow,two_mul,pow_add]
        ring
      _ ≤ _ := by rw [hx]; gcongr
  · simp [Nat.choose_eq_zero_of_lt (by omega : d-i < h)]

end
end OMA.A274721.Interpolation.SmallPoly
