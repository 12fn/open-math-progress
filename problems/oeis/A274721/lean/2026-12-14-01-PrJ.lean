import PrC
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

theorem cube (hp : p.Prime) :
    ∃ Z : GaussianInt[X],
      X^(3*p) = C (I^p) + C (p:GaussianInt)*Z + q^p * (X+C I)^p := by
  obtain ⟨U,h⟩ := fresh hp (q * (X+C I)) (C I)
  have e : q * (X+C I) + C I = X^3 := by
    have hI : (C I)^2 = (-1:GaussianInt[X]) := by
      rw [← map_pow,show I^2 = -1 by decide,map_neg,map_one]
    unfold q
    linear_combination -X*hI
  rw [e,← pow_mul,mul_pow,← map_pow] at h
  exact ⟨U,by rw [h]; ring⟩

theorem cube_expand (hp : p.Prime) (r t : ℕ) :
    ∃ (a : GaussianInt) (U V : GaussianInt[X]),
      X^(r+3*p*t) = C a * X^r + C (p:GaussianInt)*U + q^p*V := by
  obtain ⟨Z,hz⟩ := cube hp
  induction t with
  | zero => exact ⟨1,0,0,by simp⟩
  | succ t ih =>
    obtain ⟨a,U,V,h⟩ := ih
    let A : GaussianInt[X] := X^(r+3*p*t)
    refine ⟨a*I^p,U*C (I^p)+A*Z,V*C (I^p)+A*(X+C I)^p,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,pow_add,hz,map_mul]
    unfold A
    linear_combination C (I^p)*h

end
end OMA.A274721.Interpolation.PrimeFactor
