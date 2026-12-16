import DivisorG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


lemma mass_algebra {d a g n : ℕ} {r : ℝ} (ha : 3 ≤ a) (hd : a ≤ d)
    (hr : 1 ≤ r) (hh : ((a:ℝ)+1)^d ≤ (5*r^3)^a)
    (hb : r^(a-2) ≤ (6*(n:ℝ))^(d*(g-1))) :
    a+1 ≤ 5*(6*n)^(9*(g-1)) := by
  have h1 := pow_le_pow_left₀ (by positivity) hh (a-2)
  rw [mul_pow,← pow_mul (a := r),mul_pow,← pow_mul,← pow_mul,← pow_mul] at h1
  have h2 := pow_le_pow_left₀ (by positivity) hb (9*(a-2))
  rw [← pow_mul,← pow_mul] at h2
  have h3 : r^(3*a*(a-2)) ≤ (6*(n:ℝ))^(9*(g-1)*(d*(a-2))) := by
    rw [show 9*(g-1)*(d*(a-2)) = d*(g-1)*(9*(a-2)) by ring]
    exact (pow_le_pow_right₀ hr (by
      have h4 : 3*a ≤ 9*(a-2) := by omega
      rw [mul_comm (a-2) (9*(a-2))]
      exact Nat.mul_le_mul_right (a-2) h4)).trans h2
  have h5 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) (Nat.mul_le_mul_right (a-2) hd)
  have h6 := h1.trans (mul_le_mul h5 h3 (by positivity) (by positivity))
  rw [pow_mul (6*(n:ℝ)) (9*(g-1)),← mul_pow] at h6
  have hx : 0 < d*(a-2) := Nat.mul_pos (by omega) (by omega)
  apply (Nat.pow_le_pow_iff_left hx.ne').mp
  exact_mod_cast h6

variable {s t : Multiset ℕ} {u : ℝ} {a : ℕ}

lemma MatchAt.max_mass (h : MatchAt s t u) (ha : a ∈ s) (h3 : 3 ≤ a)
    (hm : ∀ e ∈ s, e ≤ a) :
    a+1 ≤ 5*(6*s.card)^(9*((minpoly ℤ u).natDegree-1)) := by
  have hu := h.hu
  apply mass_algebra h3 (Multiset.le_sum_of_mem ha) (one_le_inv₀ hu |>.mpr h.hv.le)
    _ (h.outer_power ha h3)
  exact le_trans (by exact_mod_cast divisor_mass h.hs hm)
    (pow_le_pow_left₀ (by positivity) h.divisor_upper _)

lemma sum_parts {s : Multiset ℕ} {a : ℕ} (hm : ∀ e ∈ s, e ≤ a) : s.sum ≤ s.card*a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,add_mul,one_mul,add_comm _ a]
    exact Nat.add_le_add (hm _ (Multiset.mem_cons_self _ _))
      (ih (fun i hi => hm _ (Multiset.mem_cons_of_mem hi)))

lemma MatchAt.mass_bound (h : MatchAt s t u) (hl : ∃ x ∈ s, 3 ≤ x) :
    s.sum ≤ (6*s.card)^(9*(minpoly ℤ u).natDegree) := by
  obtain ⟨a,ha,hle⟩ := s.toFinset.exists_max_image id (by simpa using h.sn)
  have hm : ∀ e ∈ s, e ≤ a := fun e he => hle e (Multiset.mem_toFinset.mpr he)
  obtain ⟨x,hx,h3⟩ := hl
  have hh := h.max_mass (Multiset.mem_toFinset.mp ha) (h3.trans (hm x hx)) hm
  have hcard := h.multi
  have hd := h.degree_bounds
  apply (sum_parts hm).trans
  apply (Nat.mul_le_mul_left s.card ((Nat.le_succ a).trans hh)).trans
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ (show s.card*5 ≤ 6*s.card by omega)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

end
end Granvik
