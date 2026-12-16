import Check11
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def beta (c : GaussianInt) := ι (star c) / ι c

theorem nonzero (hc : Short n c) : c ≠ 0 := by
  intro e
  have := hc.1
  simp [e] at this

theorem dist_eq (hc : Short n c) :
    ‖beta c - α^n‖ * ‖ι (J^n*c)‖ = 2 := by
  have e : beta c - α^n = delta n c * α^n := by
    rw [beta,delta,twist]
    have := alpha_ne
    have hc' := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
    field_simp
  have ha : ‖α‖ = 1 := by
    rw [α,norm_div,length_star,length_eq,div_self (by positivity)]
  have b := congrArg (fun z : ℂ => ‖z‖) (delta_identity n hc.1)
  simp only [norm_mul, Complex.norm_I,Complex.norm_ofNat,mul_one] at b
  rwa [e,norm_mul,norm_pow,ha,one_pow,mul_one]

def integralEval (P : GaussianInt[X]) (d : ℕ) (c : GaussianInt) :=
  ∑ i ∈ Finset.range (d+1), P.coeff i * (star c)^i * c^(d-i)

theorem map_integralEval {K : Type*} [Field K] (φ : GaussianInt →+* K)
    (hd : P.natDegree ≤ d) (hc : φ c ≠ 0) :
    φ (integralEval P d c) = (P.map φ).eval (φ (star c) / φ c) * φ c ^ d := by
  rw [integralEval,map_sum,eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hd)),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul,map_mul,map_pow,map_pow,coeff_map,div_pow]
  conv_rhs => arg 2; rw [← Nat.add_sub_of_le hi',pow_add]
  field_simp

end
end OMA.A274721.Interpolation.SmallPoly
