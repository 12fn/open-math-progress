import C

namespace Granvik
open Polynomial
noncomputable section
def capSum (s : Multiset ℕ) (k : ℕ) := (s.map (min k)).sum

def weight (j k : ℕ) : ℚ := (j + (k : ℚ)) / (k + 1 : ℚ)

lemma weight_pos {j : ℕ} (hj : 1 ≤ j) (k : ℕ) : 0 < weight j k := by
  unfold weight
  positivity

lemma weight_ge {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    1 ≤ weight j k / weight j (k+1) := by
  rw [one_le_div (weight_pos hj _)]
  unfold weight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have : (1 : ℚ) ≤ j := by exact_mod_cast hj
  linarith

lemma telescoping {j : ℕ} (hj : 1 ≤ j) (e D : ℕ) :
    weight j D ^ e * ∏ k ∈ Finset.range D,
      (weight j k / weight j (k+1)) ^ min (k+1) e =
    (∏ k ∈ Finset.range (min D e), weight j k) * weight j D ^ (e-D) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.prod_range_succ, mul_left_comm, div_pow]
    by_cases he : e ≤ D
    · rw [min_eq_right (by omega : e ≤ D+1), Nat.sub_eq_zero_of_le (by omega : e ≤ D+1),
        pow_zero, mul_one]
      rw [min_eq_right he, Nat.sub_eq_zero_of_le he, pow_zero, mul_one] at ih
      rw [← ih]
      have hn := (weight_pos hj (D+1)).ne'
      field_simp
    · rw [min_eq_left (by omega : D+1 ≤ e), Finset.prod_range_succ]
      rw [min_eq_left (by omega : D ≤ e)] at ih
      have hn := (weight_pos hj (D+1)).ne'
      have ho := (weight_pos hj D).ne'
      have heq : e = D+1 + (e-(D+1)) := by omega
      have h1 : weight j D ^ e = weight j D ^ D * weight j D ^ (e-D) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : D ≤ e)]
      have h2 : weight j (D+1) ^ e =
          weight j (D+1) ^ (D+1) * weight j (D+1) ^ (e-(D+1)) := by
        rw [← pow_add, ← heq]
      rw [h1, mul_right_comm] at ih
      have h3 := mul_right_cancel₀ (pow_ne_zero (e-D) ho) ih
      rw [h2, ← h3, pow_succ (weight j D) D]
      field_simp

lemma weight_choose {j : ℕ} (hj : 1 ≤ j) (e : ℕ) :
    (∏ k ∈ Finset.range e, weight j k) = ((e+j-1).choose e : ℚ) := by
  unfold weight
  rw [Finset.prod_div_distrib, eval_prod_range_add e j hj]
  have hfac : (∏ k ∈ Finset.range e, ((k : ℚ)+1)) = (e.factorial : ℚ) := by
    rw [Nat.factorial_eq_prod_range_add_one]
    push_cast
    rfl
  rw [hfac, mul_div_cancel_left₀ _ (by positivity)]
lemma weight_formula {j : ℕ} (hj : 1 ≤ j) (s : Multiset ℕ) (D : ℕ) (hD : s.sum ≤ D) :
    (sigPolyVal s j : ℚ) = weight j D ^ s.sum * ∏ k ∈ Finset.range D,
      (weight j k / weight j (k+1)) ^ capSum s (k+1) := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal, capSum]
  | cons e s ih =>
    rw [Multiset.sum_cons] at hD
    have he : e ≤ D := by omega
    have hw := telescoping hj e D
    rw [min_eq_right he, Nat.sub_eq_zero_of_le he, pow_zero, mul_one, weight_choose hj] at hw
    have hc (k : ℕ) : capSum (e ::ₘ s) k = min k e + capSum s k := by simp [capSum]
    simp only [hc, Multiset.sum_cons, pow_add, Finset.prod_mul_distrib]
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton,
      Nat.cast_mul, ← hw, ih (by omega), mul_mul_mul_comm]

variable {s t : Multiset ℕ} {u : ℝ}

lemma count_order (hd : s.sum = t.sum) (hle : ∀ k, capSum s k ≤ capSum t k)
    {j : ℕ} (hj : 1 ≤ j) : sigPolyVal s j ≤ sigPolyVal t j := by
  suffices (sigPolyVal s j : ℚ) ≤ sigPolyVal t j by exact_mod_cast this
  rw [weight_formula hj s t.sum hd.le, weight_formula hj t t.sum le_rfl, hd]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod ?_ ?_) (pow_nonneg (weight_pos hj _).le _)
  · exact fun i _ => pow_nonneg (zero_le_one.trans (weight_ge hj i)) _
  · exact fun i _ => pow_le_pow_right₀ (weight_ge hj i) (hle _)

lemma Collision.cap_cross (c : Collision s t u) : ∃ k, capSum s k < capSum t k := by
  by_contra! h
  obtain ⟨j, hj, hlt⟩ := c.cross
  exact hlt.not_ge (count_order c.total.symm h (by omega))

lemma cap_full {k : ℕ} (h : ∀ e ∈ s, e ≤ k) : capSum s k = s.sum := by
  have he : s.map (min k) = s.map id := Multiset.map_congr rfl fun e he => min_eq_right (h e he)
  simp [capSum, he]

lemma cap_le (s : Multiset ℕ) (k : ℕ) : capSum s k ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [capSum]
  | cons e s ih =>
    simp only [capSum, Multiset.map_cons, Multiset.sum_cons] at *
    exact Nat.add_le_add (min_le_right k e) ih

lemma cap_lower (s : Multiset ℕ) (k : ℕ) : min k s.sum ≤ capSum s k := by
  induction s using Multiset.induction_on with
  | empty => simp [capSum]
  | cons e s ih =>
    simp only [capSum, Multiset.map_cons, Multiset.sum_cons] at *
    omega

lemma Collision.not_singleton (c : Collision s t u) (e : ℕ) : s ≠ {e} := by
  intro h
  subst s
  obtain ⟨k, hk⟩ := c.symm.cap_cross
  have ht := cap_lower t k
  rw [← c.total, Multiset.sum_singleton] at ht
  simp only [capSum, Multiset.map_singleton, Multiset.sum_singleton] at hk
  exact hk.not_ge ht

lemma Collision.large (c : Collision s t u) :
    (∃ e ∈ s, 3 ≤ e) ∨ (∃ e ∈ t, 3 ≤ e) := by
  by_contra! h
  have aux (s t : Multiset ℕ) (c : Collision s t u) (hs : ∀ e ∈ s, e < 3) :
      capSum s 1 < capSum t 1 := by
    obtain ⟨k,hk⟩ := c.cap_cross
    rcases k with _|_|k
    · simp [capSum] at hk
    · exact hk
    · rw [cap_full (s := s) (k := k+2) (fun e he => by have := hs e he; omega),
        c.total] at hk
      exact False.elim (hk.not_ge (cap_le _ _))
  exact (aux s t c h.1).not_gt (aux t s c.symm h.2)

end
end Granvik
