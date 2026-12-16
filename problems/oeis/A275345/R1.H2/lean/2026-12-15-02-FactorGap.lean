import ModGap
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {p a b : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {s t : Multiset ℕ} {u : ℝ}

lemma Weighs.exact_red (h : Weighs p Q a) (hd : 0 < s.sum) (hp : s.sum < p^2)
    (he : shifted s = Q*R) (hl : p ≤ s.sum+1)
    (hv : ¬ (p:ℤ) ∣ (shifted s).coeff (s.sum+1-p)) :
    ∃ T : (ZMod p)[X], red p Q = X^a*T ∧ T.eval 0 ≠ 0 := by
  obtain ⟨b,hb,_,_,hdeg⟩ := h.side hd hp he
  obtain ⟨T,hT⟩ := h.red_dvd
  refine ⟨T,hT,?_⟩
  intro hz
  have hx : X ∣ T := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,hz])
  have hh : X^(a+1+b) ∣ red p (shifted s) := by
    rw [he,show red p (Q*R) = red p Q * red p R from Polynomial.map_mul _,hT,pow_add,
      pow_succ]
    exact mul_dvd_mul (mul_dvd_mul_left _ hx) hb.red_dvd
  have hn := (X_pow_dvd_iff.mp hh) (s.sum+1-p) (by omega)
  rw [red,coeff_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
  exact hv hn

lemma unshift {T : (ZMod p)[X]} (hm : Q.Monic)
    (hT : red p (Q.comp (X+1)) = X^a*T) (h0 : T.eval 0 ≠ 0) :
    ∃ H : (ZMod p)[X], H ∣ red p Q ∧ IsCoprime H (1-X) ∧
      Q.natDegree = a+H.natDegree := by
  have h1 : red p Q = (X-1)^a * T.comp (X-1) := by
    have hh := congrArg (fun P => Polynomial.comp P (X-1)) hT
    rw [red,map_comp,Polynomial.map_add,map_X,Polynomial.map_one,comp_assoc,
      add_comp,X_comp,one_comp,sub_add_cancel,comp_X,mul_comp,pow_comp,X_comp] at hh
    exact hh
  have hn : (T.comp (X-1)).eval 1 ≠ 0 := by
    rw [eval_comp,eval_sub,eval_X,eval_one,sub_self]; exact h0
  refine ⟨T.comp (X-1),⟨_,h1.trans (mul_comm _ _)⟩,(avoid_one hn).symm,?_⟩
  have hd := congrArg natDegree h1
  have hne : T.comp (X-1) ≠ 0 := by intro h; simp [h] at hn
  rw [red,hm.natDegree_map,natDegree_mul (pow_ne_zero a (by
    rw [← C_1];exact X_sub_C_ne_zero _)) hne,natDegree_pow,← C_1,natDegree_X_sub_C,
    mul_one] at hd
  exact hd

lemma MatchAt.shifted_dvd_mp (h : MatchAt s t u) :
    (minpoly ℤ u).comp (X+1) ∣ shifted s := by
  obtain ⟨R,hR⟩ := h.left_dvd
  rw [shifted,hR,mul_comp]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma MatchAt.mp_weight (h : MatchAt s t u) (p : ℕ) :
    ∃ a, Weighs p ((minpoly ℤ u).comp (X+1)) a := by
  apply weigh_exists
  rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add]
  exact h.eval_one_ne

lemma MatchAt.prime_square (h : MatchAt s t u) (hp : s.sum < p^2) :
    p*padicValInt p ((minpoly ℤ u).eval 1)+s.sum%p+1 ≤ (minpoly ℤ u).natDegree+p := by
  have hd := h.degree_bounds
  obtain ⟨a,ha⟩ := h.mp_weight p
  obtain ⟨R,hR⟩ := h.shifted_dvd_mp
  obtain ⟨b,hb,hr,hk,hl⟩ := ha.side (by omega) hp hR
  have hv := hb.bottom hr
  have hi := Nat.div_add_mod s.sum p
  rw [← hk,mul_add,coeff_zero_eq_eval_zero (p := (minpoly ℤ u).comp _),eval_comp,
    eval_add,eval_X,eval_one,zero_add] at hi
  have hm : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1:ℤ)
  have hx : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1:ℤ)
  have hh := ha.top ((minpoly.monic h.integral).comp hm (by omega))
  rw [natDegree_comp,hx,mul_one] at hh
  omega


lemma MatchAt.residual_part (h : MatchAt s t u)
    (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1)
    {H : (ZMod p)[X]} (hh : H ∣ red p (minpoly ℤ u)) (hc : IsCoprime H (1-X)) :
    H.natDegree ≤ (gcd (residual s p) (residual t p)).natDegree := by
  have l := hh.trans (h.red_dvd p)
  have r := hh.trans (h.flip.red_dvd p)
  rw [radix_chunk hs hp] at l
  rw [radix_chunk ht (by rwa [← h.hd])] at r
  have hv : H ∣ gcd (residual s p) (residual t p) :=
    dvd_gcd (hc.pow_right.dvd_of_dvd_mul_left l) (hc.pow_right.dvd_of_dvd_mul_left r)
  exact natDegree_le_of_dvd hv
    (ne_zero_of_dvd_ne_zero (residual_ne s p) (gcd_dvd_left _ _))

def firstMismatch (s t : Multiset ℕ) (p : ℕ) : Prop :=
  ¬ (p:ℤ)^(s.sum/p) ∣
    (shifted s).coeff (s.sum%p+1) - (shifted t).coeff (s.sum%p+1)

lemma MatchAt.degree_split (h : MatchAt s t u) (hp : s.sum < p^2) (hl : p ≤ s.sum+1)
    (hdiff : firstMismatch s t p) (hv : ¬ (p:ℤ) ∣ (shifted s).coeff (s.sum+1-p)) :
    ∃ H : (ZMod p)[X], H ∣ red p (minpoly ℤ u) ∧ IsCoprime H (1-X) ∧
      (minpoly ℤ u).natDegree = p*padicValInt p ((minpoly ℤ u).eval 1) + H.natDegree := by
  have hd := h.degree_bounds
  obtain ⟨a,ha⟩ := h.mp_weight p
  obtain ⟨R,hR⟩ := h.shifted_dvd_mp
  obtain ⟨S,hS⟩ := h.flip.shifted_dvd_mp
  have he := ha.first_drop (by
      rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add]
      exact h.eval_one_ne) (by omega) hp h.hd hR hS hdiff
  rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add] at he
  obtain ⟨T,hT,h0⟩ := ha.exact_red (by omega) hp hR hl hv
  rw [← he]
  exact unshift (minpoly.monic h.integral) hT h0

lemma MatchAt.degree_mod (h : MatchAt s t u) (hp : s.sum < p^2) (hl : p ≤ s.sum+1)
    (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hdiff : firstMismatch s t p) (hv : ¬ (p:ℤ) ∣ (shifted s).coeff (s.sum+1-p)) :
    (minpoly ℤ u).natDegree % p ≤ (gcd (residual s p) (residual t p)).natDegree := by
  obtain ⟨H,hh,hc,he⟩ := h.degree_split hp hl hdiff hv
  rw [he,Nat.mul_add_mod]
  exact (Nat.mod_le _ _).trans (h.residual_part hs ht hl hh hc)

end
end Granvik
