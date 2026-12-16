import PrJ
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def high (k p j : ℕ) := (q^p * X^j) %ₘ q^k

theorem high_sum (hk : p ≤ k) (V : GaussianInt[X]) :
    ∃ b : Fin (2*(k-p)) → GaussianInt,
      (q^p * V) %ₘ q^k = ∑ j, b j • high k p j.val := by
  have d : (q^(k-p)).degree ≤ (↑(2*(k-p):ℕ)) := by
    rw [degree_eq_natDegree (q_monic.pow _).ne_zero,natDegree_pow,q_deg,mul_comm (k-p)]
  let b (j : Fin (2*(k-p))) := (V %ₘ q^(k-p)).coeff j.val
  have e : V %ₘ q^(k-p) = ∑ j, b j • (X^j.val : GaussianInt[X]) := by
    simp only [b,smul_eq_C_mul,C_mul_X_pow_eq_monomial]
    exact (sum_modByMonic_coeff (p:=V) (q_monic.pow _) d).symm
  refine ⟨b,?_⟩
  have he : V = (∑ j, b j • (X^j.val : GaussianInt[X])) + q^(k-p) * (V /ₘ q^(k-p)) :=
    by rw [← e,modByMonic_add_div]
  conv_lhs => rw [he,mul_add,← mul_assoc (q^p) (q^(k-p)),← pow_add,Nat.add_sub_of_le hk,
    add_modByMonic,self_mul_modByMonic (q_monic.pow _),add_zero]
  rw [Finset.mul_sum,← modByMonicHom_apply,map_sum]
  simp only [mul_smul_comm,map_smul,modByMonicHom_apply,high]

end
end OMA.A274721.Interpolation.PrimeFactor
