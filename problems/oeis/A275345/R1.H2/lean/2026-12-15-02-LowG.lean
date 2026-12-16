import TopG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {p a b : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {s t : Multiset ℕ} {u : ℝ}

lemma Weighs.endpoint (h : Weighs p Q a) (hd : 0 < s.sum) (hp : s.sum < p^2)
    (he : shifted s = Q*R) (hl : p ≤ s.sum+1)
    (hv : ¬ (p:ℤ) ∣ (shifted s).coeff (s.sum+1-p)) :
    ¬ (p : ℤ) ∣ Q.coeff a := by
  obtain ⟨T,hT,h0⟩ := h.exact_red hd hp he hl hv
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod p)) (Q.coeff a) ≠ 0
  rw [← coeff_map]
  change (red p Q).coeff a ≠ 0
  rw [hT]
  have hco := coeff_X_pow_mul T a 0
  rw [zero_add, coeff_zero_eq_eval_zero] at hco
  rw [hco]
  exact h0

lemma MatchAt.low_avoid (h : MatchAt s t u) (hp : s.sum < p^2) (hl : p ≤ s.sum+1)
    (hdiff : firstMismatch s t p) (hv : ¬ (p:ℤ) ∣ (shifted s).coeff (s.sum+1-p))
    {A B : ℤ[X]} (hc : LowTerms p (A * shifted s + B * shifted t)) :
    IsCoprime (red p (minpoly ℤ u)) (1-X) := by
  have hd := h.degree_bounds
  obtain ⟨a,ha⟩ := h.mp_weight p
  obtain ⟨R,hR⟩ := h.shifted_dvd_mp
  obtain ⟨S,hS⟩ := h.flip.shifted_dvd_mp
  have he := ha.first_drop (by
      rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add]
      exact h.eval_one_ne) (by omega) hp h.hd hR hS hdiff
  rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add] at he
  have ha' := ha.low_factor (ha.endpoint (by omega) hp hR hl hv)
    (dvd_add (dvd_mul_of_dvd_right h.shifted_dvd_mp A)
      (dvd_mul_of_dvd_right h.flip.shifted_dvd_mp B)) hc
  apply IsCoprime.symm
  apply avoid_one
  intro hz
  have ho := (red_one p _).mp hz
  have hw : 1 ≤ padicValInt p ((minpoly ℤ u).eval 1) :=
    (ord_power h.eval_one_ne).mp (by simpa using ho)
  exact ha'.not_ge (he.symm ▸ Nat.le_mul_of_pos_right _ hw)

lemma MatchAt.linear_test (h : MatchAt s t u) (hp : s.sum < p^2) (hl : p ≤ s.sum+1)
    (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hdiff : firstMismatch s t p) (hv : ¬ (p:ℤ) ∣ (shifted s).coeff (s.sum+1-p))
    {A B : ℤ[X]} (hc : LowTerms p (A * shifted s + B * shifted t)) :
    (minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree :=
  h.residual_bound hs ht hl (h.low_avoid hp hl hdiff hv hc)

end
end Granvik
