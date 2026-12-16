import OuterG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


lemma reverse_bernoulli {m k : ℕ} (hm : 0 < m) :
    (m:ℝ)^k * ((m:ℝ)+1) ≥ ((m:ℝ)+1)^k * ((m:ℝ)+1-k) := by
  have ht : (0:ℝ) < m := by exact_mod_cast hm
  have he := one_add_mul_le_pow (show (-2:ℝ) ≤ -1/((m:ℝ)+1) by
    rw [le_div_iff₀ (by positivity)];linarith) k
  rw [show 1+(-1:ℝ)/((m:ℝ)+1) = m/((m:ℝ)+1) by field_simp;ring,div_pow] at he
  field_simp at he
  linarith

lemma step_concave (n : ℕ) : (n+2)^n ≤ (n+1)^(n+1) := by
  have hh := reverse_bernoulli (m := n+1) (k := n) (by omega)
  rw [Nat.cast_add_one,show (n:ℝ)+1+1=(n:ℝ)+2 by ring,
    show (n:ℝ)+2-n=2 by ring] at hh
  have hv : ((n:ℝ)+2)^n ≤ ((n:ℝ)+1)^(n+1) := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (show (n:ℝ)+2 ≤ 2*(n+1) by linarith)
      (show 0 ≤ ((n:ℝ)+1)^n by positivity)]
  exact_mod_cast hv

lemma divisor_power {e a : ℕ} (he : 1 ≤ e) (ha : e ≤ a) :
    (a+1)^e ≤ (e+1)^a := by
  induction a, ha using Nat.le_induction with
  | base => exact le_rfl
  | succ a ha ih =>
    apply (Nat.pow_le_pow_iff_left (by omega : a ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_comm e a,pow_mul,mul_comm (a+1) a]
    apply (Nat.pow_le_pow_left (step_concave a) e).trans
    rw [← pow_mul,mul_comm (a+1) e,pow_mul,pow_mul (e+1)]
    exact Nat.pow_le_pow_left ih _

lemma divisor_mass {s : Multiset ℕ} {a : ℕ} (hs : ∀ e ∈ s, 1 ≤ e)
    (ha : ∀ e ∈ s, e ≤ a) : (a+1)^s.sum ≤ sigPolyVal s 2 ^ a := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    have he := divisor_power (hs e (Multiset.mem_cons_self _ _)) (ha e (Multiset.mem_cons_self _ _))
    have hh := ih (fun i hi => hs _ (Multiset.mem_cons_of_mem hi))
      (fun i hi => ha _ (Multiset.mem_cons_of_mem hi))
    rw [Multiset.sum_cons,pow_add,show sigPolyVal (e ::ₘ s) 2 =
      (e+1)*sigPolyVal s 2 by simp [sigPolyVal,Nat.choose_succ_self_right],mul_pow]
    exact Nat.mul_le_mul he hh

lemma MatchAt.divisor_upper {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    (sigPolyVal s 2 : ℝ) ≤ 5*(u⁻¹)^3 := by
  have hu := h.hu
  have hv : u ≤ 4/5 := by
    by_contra! hh
    have he := HR_strictMono h.hs h.sn (by norm_num : (0:ℝ) ≤ 4/5) hh h.hv
    exact (HR_four_fifths_gt_one h.hs h.sn).not_ge (he.le.trans h.es.le)
  have hs := (summable_sigPolyVal_norm s hu.le h.hv).le_tsum 2 (fun j _ => by positivity)
  rw [tsum_sigPolyVal_of_HR_eq_one h.hs h.sn hu h.hv h.es,
    ← one_div,le_div_iff₀ (mul_pos hu (sub_pos.mpr h.hv))] at hs
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ (sigPolyVal s 2 : ℝ)*u^3 by positivity)
    (show 0 ≤ 4-5*u by linarith)]

end
end Granvik
