import RB
namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

def phi (p : ℕ) : GaussianInt[X] := X^2 - (C (I^p) * X + 1)

theorem phi_monic (p : ℕ) : (phi p).Monic := by
  unfold phi
  apply monic_X_pow_sub
  compute_degree!

theorem phi_degree (p : ℕ) : (phi p).natDegree = 2 := by
  unfold phi
  compute_degree!

theorem phi_power (hp : p.Prime) (r : ℕ) :
    ∃ Z : GaussianInt[X], ((phi p)^r).comp (X^p) = q^(p*r)+C (p:GaussianInt)*Z := by
  obtain ⟨U,h⟩ := q_fresh hp
  have e : (phi p).comp (X^p) = q^p + C (p:GaussianInt)*U := by
    rw [phi,sub_comp,pow_comp,X_comp,add_comp,mul_comp,C_comp,X_comp,one_comp,h]
    ring
  rw [pow_comp,pow_mul]
  have ht : C (p:GaussianInt) ∣ (phi p).comp (X^p) - q^p := by
    rw [e,add_sub_cancel_left]
    exact dvd_mul_right _ _
  obtain ⟨Z,hz⟩ := ht.trans (sub_dvd_pow_sub_pow _ _ r)
  exact ⟨Z,by rw [← hz];ring⟩

theorem reduce_powers (m : ℕ) (P V A : GaussianInt[X]) (hm : P.Monic)
    (hd : P.degree ≤ (m:ℕ)) :
    ∃ (a : Fin m → GaussianInt) (B : GaussianInt[X]),
      A.comp V = (∑ i, a i • (V^i.val)) + P.comp V * B := by
  let a (j : Fin m) := (A %ₘ P).coeff j.val
  have e : A %ₘ P = ∑ j, a j • (X^j.val : GaussianInt[X]) := by
    simp only [a,smul_eq_C_mul,C_mul_X_pow_eq_monomial]
    exact (sum_modByMonic_coeff (p:=A) hm hd).symm
  refine ⟨a,(A /ₘ P).comp V,?_⟩
  conv_lhs => rw [← modByMonic_add_div A P,e]
  simp only [add_comp,mul_comp,sum_comp,smul_eq_C_mul,C_comp,pow_comp,X_comp]

end
end OMA.A274721.Interpolation.Layers
