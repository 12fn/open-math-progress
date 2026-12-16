import Block
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma MatchAt.small_avoid (h : MatchAt s t u) (hp : ∀ e ∈ s, e < p)
    (hd : s.sum < 2*p) (hg : (minpoly ℤ u).natDegree < s.sum+1-p) :
    IsCoprime (red p (minpoly ℤ u)) (1-X) := by
  apply IsCoprime.symm
  apply avoid_one
  intro hz
  have hq := (red_one p _).mp hz
  have hpos := (Fact.out : p.Prime).pos
  have hf : (1-X)^(s.sum+1-p) ∣ red p (radix s) := by
    rw [radix_chunk hp (by omega)]
    exact dvd_mul_right _ _
  have hdiv := ramified_factor h.left_dvd (once_radix (by omega) hd) hq hf
  have hm := minpoly.monic h.integral
  have hdeg := natDegree_le_of_dvd hdiv (hm.map _).ne_zero
  rw [red, hm.natDegree_map, natDegree_pow, ← neg_sub, natDegree_neg, ← C_1,
    natDegree_X_sub_C, mul_one] at hdeg
  omega

lemma MatchAt.block_dvd (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hg : (minpoly ℤ u).natDegree < s.sum+1-p) :
    red p (minpoly ℤ u) ∣ red p (chunk s p) - red p (chunk t p) := by
  have hc := h.small_avoid hs hd hg
  have hx : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have l := h.red_dvd p
  have r := h.flip.red_dvd p
  rw [radix_chunk hs (by omega)] at l
  rw [radix_chunk ht (by rw [← h.hd]; omega), ← h.hd] at r
  have hm := dvd_sub (hc.pow_right.dvd_of_dvd_mul_left r) (hc.pow_right.dvd_of_dvd_mul_left l)
  rw [sub_sub_sub_cancel_left, ← mul_sub] at hm
  exact hx.pow_right.dvd_of_dvd_mul_left hm

lemma MatchAt.gap (h : MatchAt s t u) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hsa : ∀ e ∈ s, e ≤ a) (htb : ∀ e ∈ t, e ≤ b)
    (hpa : a < p) (hpb : b < p) (hd : s.sum < 2*p)
    (hne : red p (chunk s p) ≠ red p (chunk t p)) :
    s.sum+1-p ≤ (minpoly ℤ u).natDegree ∨
      (minpoly ℤ u).natDegree + min a b + 2 ≤ p := by
  by_cases hg : s.sum+1-p ≤ (minpoly ℤ u).natDegree
  · exact Or.inl hg
  right
  have hdiv := h.block_dvd (fun e he => lt_of_le_of_lt (hsa e he) hpa)
    (fun e he => lt_of_le_of_lt (htb e he) hpb) hd (lt_of_not_ge hg)
  have hx : X ∣ red p (chunk s p) - red p (chunk t p) := by
    rw [X_dvd_iff, coeff_sub, chunk_coeff, chunk_coeff]
    simp [counts,sigPolyVal_one]
  have hc : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have hle := natDegree_le_of_dvd (hc.mul_dvd hdiv hx) (sub_ne_zero.mpr hne)
  have hm := minpoly.monic h.integral
  rw [natDegree_mul (show red p (minpoly ℤ u) ≠ 0 from (hm.map _).ne_zero) X_ne_zero, natDegree_X, red, hm.natDegree_map] at hle
  have hle' := hle.trans (natDegree_sub_le _ _)
  rw [chunk_degree ha hsa hpa, chunk_degree hb htb hpb] at hle'
  omega


lemma MatchAt.gap_of_ne (h : MatchAt s t u) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hsa : ∀ e ∈ s, e ≤ a) (htb : ∀ e ∈ t, e ≤ b)
    (hpa : a < p) (hpb : b < p) (hd : s.sum < 2*p) (hne : a ≠ b) :
    s.sum+1-p ≤ (minpoly ℤ u).natDegree ∨
      (minpoly ℤ u).natDegree + min a b + 2 ≤ p := by
  apply h.gap ha hb hsa htb hpa hpb hd
  intro he
  have hh := congrArg natDegree he
  rw [chunk_degree ha hsa hpa, chunk_degree hb htb hpb] at hh
  omega

end
end Granvik
