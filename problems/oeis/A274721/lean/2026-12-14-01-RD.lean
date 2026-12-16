import RC
namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

theorem decompose_q (hp : p.Prime) (e r : ℕ) :
    ∃ (a : Fin (2*r) → GaussianInt) (U V : GaussianInt[X]),
      X^e = C (p:GaussianInt)*U +
        (∑ j, a j • (X^(e%p+p*j.val) : GaussianInt[X])) + q^(p*r)*V := by
  have hd : ((phi p)^r).degree ≤ (↑(2*r:ℕ)) := by
    rw [degree_eq_natDegree ((phi_monic p).pow r).ne_zero,natDegree_pow,phi_degree,mul_comm]
  obtain ⟨a,B,hb⟩ := reduce_powers (2*r) _ (X^p) (X^(e/p)) ((phi_monic p).pow r) hd
  obtain ⟨Z,hz⟩ := phi_power hp r
  rw [pow_comp,X_comp,hz] at hb
  refine ⟨a,X^(e%p)*Z*B,X^(e%p)*B,?_⟩
  calc
    (X^e : GaussianInt[X]) = X^(e%p)*(X^p)^(e/p) := by
      rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ = _ := by
      rw [hb,mul_add,Finset.mul_sum]
      simp only [pow_add,pow_mul,mul_smul_comm]
      ring

theorem high_all (k m : ℕ) (V : GaussianInt[X]) :
    ∃ b : Fin (2*(k-m)) → GaussianInt,
      (q^m * V) %ₘ q^k = ∑ j, b j • high k m j.val := by
  rcases le_total m k with h | h
  · exact high_sum h V
  · refine ⟨0,?_⟩
    simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero]
    rw [modByMonic_eq_zero_iff_dvd (q_monic.pow k)]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _

theorem layered_q (hp : p.Prime) (k e r : ℕ) :
    ∃ (a : Fin (2*r) → GaussianInt) (b : Fin (2*(k-p*r)) → GaussianInt)
      (U : GaussianInt[X]), ∀ h,
      (remq k e).coeff h = (p:GaussianInt) * U.coeff h +
        (∑ j, a j * (remq k (e%p+p*j.val)).coeff h) +
        ∑ j, b j * (high k (p*r) j.val).coeff h := by
  obtain ⟨a,U,V,hu⟩ := decompose_q hp e r
  obtain ⟨b,hb⟩ := high_all k (p*r) V
  refine ⟨a,b,U %ₘ q^k,?_⟩
  intro j
  rw [remq,hu,add_modByMonic,hb,add_modByMonic,← smul_eq_C_mul,smul_modByMonic]
  have he : (∑ j, a j • (X^(e%p+p*j.val) : GaussianInt[X])) %ₘ q^k =
      ∑ j, a j • remq k (e%p+p*j.val) := by
    rw [← modByMonicHom_apply,map_sum]
    simp only [map_smul,modByMonicHom_apply,remq]
  rw [he]
  simp only [coeff_add,coeff_smul,smul_eq_mul,finsetSum_coeff]

end
end OMA.A274721.Interpolation.Layers
