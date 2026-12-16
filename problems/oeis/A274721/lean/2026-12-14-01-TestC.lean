import TestB
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

theorem weight_deriv (Q : ℂ[X]) (n : ℕ) (hh : h ≤ d) :
    2^h * weight (hasseDeriv h Q) (d-h) n ≤ (d.choose h : ℝ) * weight Q d n := by
  let f : ℕ → ℝ := fun i => ‖Q.coeff i‖ * 2^i * ((5:ℝ)^n)^(d-i)
  have hs : Finset.Ico h (d+1) ⊆ Finset.range (d+1) :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  calc
    _ ≤ (d.choose h : ℝ) * ∑ i ∈ Finset.Ico h (d+1), f i := by
      rw [Finset.sum_Ico_eq_sum_range,show d+1-h = d-h+1 by omega,weight,
        Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hch : ((i+h).choose h : ℝ) ≤ d.choose h := by
        exact_mod_cast Nat.choose_le_choose h (show i+h ≤ d by omega)
      dsimp [f]
      rw [hasseDeriv_coeff,norm_mul,Complex.norm_natCast,add_comm h i,
        show d-(i+h) = d-h-i by omega,pow_add]
      have hpos : 0 ≤ ‖Q.coeff (i+h)‖ * (2^i * 2^h) * ((5:ℝ)^n)^(d-h-i) := by positivity
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hch hpos)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => by dsimp [f]; positivity

theorem hasse_map {K : Type*} [Field K] (φ : GaussianInt →+* K)
    (P : GaussianInt[X]) (h : ℕ) :
    (hasseDeriv h P).map φ = hasseDeriv h (P.map φ) := by
  ext i
  simp [hasseDeriv_coeff]

theorem commute (Q : ℂ[X]) (a : ℂ) (h : ℕ) :
    taylor a (hasseDeriv h Q) = hasseDeriv h (taylor a Q) := by
  apply Polynomial.funext
  intro x
  rw [taylor_eval,← taylor_coeff x,taylor_taylor,taylor_coeff]

end
end OMA.A274721.Interpolation.SmallPoly
