import P

namespace Granvik
open OMA.S_oeis_a275345
open Polynomial
noncomputable section

structure Collision (s t : Multiset ℕ) (u : ℝ) : Prop where
  ps : ∀ e ∈ s, 1 ≤ e
  pt : ∀ e ∈ t, 1 ≤ e
  ns : s ≠ 0
  nt : t ≠ 0
  ne : s ≠ t
  total : s.sum = t.sum
  pos : 0 < u
  lt : u < 1
  left : HR s u = 1
  right : HR t u = 1

variable {s t : Multiset ℕ} {u : ℝ}

lemma Collision.symm (c : Collision s t u) : Collision t s u :=
  ⟨c.pt, c.ps, c.nt, c.ns, c.ne.symm, c.total.symm, c.pos, c.lt, c.right, c.left⟩

lemma Collision.cross (c : Collision s t u) :
    ∃ j : ℕ, 1 < j ∧ sigPolyVal s j < sigPolyVal t j := by
  by_contra! h
  have hle : ∀ j, sigPolyVal t j ≤ sigPolyVal s j := by
    intro j
    rcases j with _|_|j
    · simp [sigPolyVal_zero_of_ne_zero c.ps c.ns, sigPolyVal_zero_of_ne_zero c.pt c.nt]
    · simp [sigPolyVal_one]
    · exact h _ (by omega)
  apply c.ne
  apply signature_eq_of_sigPolyVal_eq c.ps c.pt
  intro j _
  refine le_antisymm ?_ (hle j)
  by_contra! hj
  have hs := summable_sigPolyVal_norm s c.pos.le c.lt
  have ht := summable_sigPolyVal_norm t c.pos.le c.lt
  have hlt := Summable.tsum_lt_tsum (i := j)
    (fun k => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle k)) (pow_nonneg c.pos.le k))
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj) (pow_pos c.pos j)) ht hs
  rw [tsum_sigPolyVal_of_HR_eq_one c.pt c.nt c.pos c.lt c.right,
    tsum_sigPolyVal_of_HR_eq_one c.ps c.ns c.pos c.lt c.left] at hlt
  exact (lt_irrefl _ hlt)

lemma Collision.root (c : Collision s t u) : aeval u (specPoly s) = 0 :=
  spec_root c.ps c.ns c.pos c.lt c.left

lemma Collision.diff (c : Collision s t u) :
    ∃ q : ℚ[X], q ≠ 0 ∧ numer s - numer t = X*q ∧ aeval u q = 0 := by
  have hdiv : X ∣ numer s - numer t := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, numer_zero, numer_zero, sub_self]
  obtain ⟨q,hq⟩ := hdiv
  refine ⟨q, fun hz => c.ne (numer_injective c.ps c.pt c.total
    (sub_eq_zero.mp (by rw [hq, hz, mul_zero]))), hq, ?_⟩
  have h1 := c.root
  have h2 := c.symm.root
  simp only [specPoly, c.total, map_sub, map_pow, map_one, map_mul, aeval_X] at h1 h2
  have h3 := congrArg (aeval u) hq
  rw [map_sub, map_mul, aeval_X] at h3
  apply mul_left_cancel₀ (pow_ne_zero 3 c.pos.ne')
  linear_combination h2 - h1 - u^2 * h3

lemma Collision.degree (c : Collision s t u) {k l : ℕ} (hk : k ∈ s) (hl : l ∈ t) :
    min k l + (minpoly ℚ u).natDegree < s.sum := by
  obtain ⟨q, hq, he, hz⟩ := c.diff
  have hd := natDegree_le_of_dvd (minpoly.dvd ℚ u hz) hq
  have hb := natDegree_sub_le (numer s) (numer t)
  rw [he, natDegree_mul X_ne_zero hq, natDegree_X] at hb
  have hs := numer_degree hk
  have ht := numer_degree hl
  have heq := c.total
  omega

lemma spec_ne (s : Multiset ℕ) : specPoly s ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp [specPoly] at this

lemma spec_degree {k : ℕ} (hk : k ∈ s) (hk' : 3 ≤ k) :
    (specPoly s).natDegree = s.sum := by
  have h : ((1-X : ℚ[X]) ^ s.sum).natDegree = s.sum := by
    rw [natDegree_pow, ← neg_sub, natDegree_neg, ← C_1, natDegree_X_sub_C, mul_one]
  have ht := numer_degree hk
  have hlt : (X^2 * numer s).natDegree < ((1-X : ℚ[X]) ^ s.sum).natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (numer_ne s), natDegree_X_pow, h]
    omega
  rw [specPoly, natDegree_sub_eq_left_of_natDegree_lt hlt, h]

lemma Collision.reducible (c : Collision s t u) {k : ℕ} (hk : k ∈ s) (hk' : 3 ≤ k) :
    ¬ Irreducible (specPoly s) := by
  intro hir
  have ha : IsAlgebraic ℚ u := ⟨specPoly s, spec_ne s, c.root⟩
  have h := (minpoly.irreducible ha.isIntegral).associated_of_dvd hir
    (minpoly.dvd ℚ u c.root)
  have hdeg := natDegree_le_of_dvd h.symm.dvd (minpoly.ne_zero ha.isIntegral)
  rw [spec_degree hk hk'] at hdeg
  obtain ⟨l,hl⟩ := Multiset.exists_mem_of_ne_zero c.nt
  have := c.degree hk hl
  omega

end
end Granvik
