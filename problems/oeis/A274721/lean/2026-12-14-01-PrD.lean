import PrC
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

theorem expand_q (hp : p.Prime) (r t : ℕ) :
    ∃ (a b : GaussianInt) (U V : GaussianInt[X]),
      X^(r+p*t) = C a * X^r + C b * X^(r+p) + C (p:GaussianInt)*U + q^p*V := by
  obtain ⟨Z,hz⟩ := q_fresh hp
  induction t with
  | zero => exact ⟨1,0,0,0,by simp⟩
  | succ t ih =>
    obtain ⟨a,b,U,V,h⟩ := ih
    refine ⟨b,a+b*I^p,U*X^p+C b*X^r*Z,V*X^p+C b*X^r,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,pow_add,h,pow_add X r p,map_add,map_mul]
    linear_combination C b*X^r*hz

theorem residue_q (hp : p.Prime) (hk : k ≤ p) (e : ℕ) :
    ∃ (a b : GaussianInt) (U : GaussianInt[X]), ∀ h,
      (remq k e).coeff h = a * (remq k (e%p)).coeff h +
        b * (remq k (e%p+p)).coeff h + (p:GaussianInt) * U.coeff h := by
  obtain ⟨a,b,U,V,h⟩ := expand_q hp (e%p) (e/p)
  rw [Nat.mod_add_div] at h
  have eq : q^p * V %ₘ q^k = 0 := by
    rw [modByMonic_eq_zero_iff_dvd (q_monic.pow k)]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _
  refine ⟨a,b,U %ₘ q^k,?_⟩
  intro j
  simp only [remq,h,add_modByMonic,eq,add_zero,← smul_eq_C_mul,smul_modByMonic,
    coeff_add,coeff_smul,smul_eq_mul]

end
end OMA.A274721.Interpolation.PrimeFactor
