import Check7
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

theorem fresh (hp : p.Prime) (A B : GaussianInt[X]) :
    ∃ Z : GaussianInt[X], (A+B)^p = A^p+B^p + C (p:GaussianInt) * Z := by
  rw [add_pow_prime_eq hp,map_natCast]
  generalize (∑ j ∈ Finset.Ioo 0 p,
    A ^ (j - 1) * B ^ (p - j - 1) * (↑(p.choose j / p) : GaussianInt[X])) = W
  exact ⟨A*B*W,by ring⟩

theorem q_fresh (hp : p.Prime) :
    ∃ Z : GaussianInt[X], (X^p)^2 = 1 + C (I^p) * X^p + q^p + C (p:GaussianInt)*Z := by
  obtain ⟨U,u⟩ := fresh hp q (C I * X + 1)
  obtain ⟨V,v⟩ := fresh hp (C I * X) 1
  rw [show q+(C I * X+1) = X^2 by unfold q; ring, v, mul_pow, one_pow,← map_pow] at u
  rw [← pow_mul,Nat.mul_comm,pow_mul] at u
  exact ⟨U+V,by rw [u]; ring⟩

end
end OMA.A274721.Interpolation.PrimeFactor
