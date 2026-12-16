import PrC
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

theorem expand_binomial (hp : p.Prime) (r t : ℕ) :
    ∃ U V : GaussianInt[X], (X+1)^(r+p*t) = (X+1)^r + C (p:GaussianInt)*U + V*X^p := by
  obtain ⟨Z,hz⟩ := fresh hp X 1
  rw [one_pow] at hz
  induction t with
  | zero => exact ⟨0,0,by simp⟩
  | succ t ih =>
    obtain ⟨U,V,h⟩ := ih
    let B := (X+1 : GaussianInt[X])^(r+p*t)
    refine ⟨U+B*Z,V+B,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,pow_add,hz]
    unfold B
    linear_combination h

theorem residue_binomial (hp : p.Prime) (e : ℕ) :
    ∃ U : GaussianInt[X], ∀ h < p,
      (e.choose h : GaussianInt) = ((e%p).choose h : GaussianInt) + (p:GaussianInt) * U.coeff h := by
  obtain ⟨U,V,h⟩ := expand_binomial hp (e%p) (e/p)
  rw [Nat.mod_add_div] at h
  refine ⟨U,?_⟩
  intro i hi
  have he := congrArg (fun z => Polynomial.coeff z i) h
  have e1 (j : ℕ) : ((X+1:GaussianInt[X])^j).coeff i = (j.choose i : GaussianInt) := by
    simpa using coeff_X_add_C_pow (1:GaussianInt) j i
  simpa only [coeff_add,e1,coeff_C_mul,coeff_mul_X_pow' _ _ _,if_neg hi.not_ge,add_zero] using he

end
end OMA.A274721.Interpolation.PrimeFactor
