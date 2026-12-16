import NormG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma coeff_mul_zero_idx (Q R : ℤ[X]) : (Q*R).coeff 0 = Q.coeff 0 * R.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_mul]

lemma choose_weighted {c : ℝ} {v : AbsoluteValue ℤ ℝ} (hv : IsNonarchimedean v)
    (hc : 0 < c) {P Q : ℤ[X]} (hm : Q.Monic) (hd : Q ∣ P) :
    ∃ i : ℕ, c^Q.natDegree * v (P.coeff 0) ≤ v (P.coeff i) * c^i * v (Q.coeff 0) := by
  obtain ⟨R,rfl⟩ := hd
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm v c (Q*R)
  refine ⟨i,?_⟩
  rw [← hi,gaussNorm_mul hv hc,coeff_mul_zero_idx,map_mul,mul_left_comm _ (v (Q.coeff 0)),
    mul_comm (v (Q.coeff 0))]
  have hq := le_gaussNorm v Q hc.le Q.natDegree
  rw [hm.coeff_natDegree,map_one,one_mul] at hq
  have hr := le_gaussNorm v R hc.le 0
  rw [pow_zero,mul_one] at hr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hq hr (v.nonneg _) (gaussNorm_nonneg _ _ hc.le)) (v.nonneg _)

variable {p K d : ℕ} [Fact p.Prime]

lemma local_dvd (hK : 0 < K) {z y : ℤ} (h : z ∣ y) :
    localNorm p K hK y ≤ localNorm p K hK z := by
  obtain ⟨l,rfl⟩ := h
  rw [map_mul]
  exact mul_le_of_le_one_right ((localNorm p K hK).nonneg _) (local_le_one hK _)

lemma select_factor {P Q : ℤ[X]} (hm : Q.Monic) (hd : Q ∣ P)
    (h0 : P.coeff 0 = -(d.factorial : ℤ))
    (hf : ∀ i, ((d-i).factorial : ℤ) ∣ P.coeff i)
    (hK : 0 < K) :
    ∃ i ≤ d, K*padicValInt p (Q.coeff 0) + i ≤
      Q.natDegree + K*padicValNat p (d.descFactorial i) := by
  let v := localNorm p K hK
  let c := 1/(p : ℝ)
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 := by unfold c; rw [one_div];exact inv_lt_one_of_one_lt₀ hp
  obtain ⟨i,hi⟩ := choose_weighted (local_ultra (p := p) hK) hc hm hd
  let j := min i d
  have hj : j ≤ d := min_le_right _ _
  refine ⟨j,hj,?_⟩
  have ha : ((d-j).factorial : ℤ) ∣ P.coeff i := by
    rw [show d-j = d-i by unfold j;omega]
    exact hf i
  have he : v (P.coeff 0) = v ((d-j).factorial : ℤ) * v (d.descFactorial j : ℤ) := by
    rw [h0,map_neg_eq_map,← map_mul,← Nat.cast_mul,Nat.factorial_mul_descFactorial hj]
  have hn : Q.coeff 0 ≠ 0 := by
    obtain ⟨R,rfl⟩ := hd
    rw [coeff_mul_zero_idx] at h0
    intro hz
    rw [hz,zero_mul] at h0
    exact (show (d.factorial : ℤ) ≠ 0 by positivity) (neg_eq_zero.mp h0.symm)
  have hle : c^Q.natDegree * v (d.descFactorial j : ℤ) ≤ c^j * v (Q.coeff 0) := by
    apply le_of_mul_le_mul_left _ (v.pos (show ((d-j).factorial : ℤ) ≠ 0 by positivity))
    rw [mul_left_comm, ← he,← mul_assoc]
    refine hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul (local_dvd hK ha)
      (pow_le_pow_of_le_one hc.le hc'.le (min_le_left _ _)) (by positivity) (v.nonneg _)) (v.nonneg _))
  have hd0 : (d.descFactorial j : ℤ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hj).ne'
  unfold v at hle
  rw [local_formula hK hd0,local_formula hK hn,
    show padicValInt p (d.descFactorial j : ℤ) = padicValNat p (d.descFactorial j) by
      simp [padicValInt],← pow_add,← pow_add,add_comm j] at hle
  by_contra! h
  exact (pow_right_strictAnti₀ hc hc' h).not_ge hle

end
end Granvik
