import FourTerm
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {s t : Multiset ℕ} {u : ℝ} {k j : ℕ}

lemma MatchAt.four_tail (h : MatchAt s t u) (hs : Quartet s)
    (hk : 1 ≤ k) (hn : 100*(k+1) ≤ s.card) (i : ℕ) :
    rayRate s u (i+4) ≤ 5*(1/2:ℝ)^k * (1/2:ℝ)^i := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one]
    exact (h.four_late hs hn (j := 3) (by decide)).trans
      (mul_le_mul_of_nonneg_right (h.rate_bound 3) (by positivity))
  | succ i ih =>
    rw [pow_succ _ i,← mul_assoc,show i+1+4=i+4+1 by omega]
    exact (h.four_late hs hn (j := i+4) (by omega)).trans
      (mul_le_mul ih (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
        (by positivity) (by positivity))

lemma MatchAt.four_sum (h : MatchAt s t u) (hs : Quartet s)
    (hk : 1 ≤ k) (hn : 100*(k+1) ≤ s.card) :
    (1-u)⁻¹ ≤ rayRate s u 3 + 25*(1/2:ℝ)^k := by
  have hh := (hasSum_nat_add_iff' 4).mpr h.rate_sum
  have he := hasSum_le (h.four_tail hs hk hn) hh (half_sum.mul_left _)
  norm_num [Finset.sum_range_succ] at he
  linarith [h.four_early hs hn (j := 0) (by decide),
    h.four_early hs hn (j := 1) (by decide),h.four_early hs hn (j := 2) (by decide)]

lemma MatchAt.four_lower (h : MatchAt s t u) (hs : Quartet s)
    (hk : 6 ≤ k) (hn : 100*(k+1) ≤ s.card) :
    (1/2:ℝ) ≤ rayRate s u 3 := by
  have ha : (1/2:ℝ)^k ≤ (1/2:ℝ)^6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hu := h.hu
  have hv := h.hv
  have hb : 1 ≤ (1-u)⁻¹ := by rw [← one_div,le_div_iff₀ (by linarith)]; linarith
  linarith [h.four_sum hs (by omega) hn]

lemma MatchAt.four_error (h : MatchAt s t u) (ht : Quartet t)
    (hk : 1 ≤ k) (hn : 100*(k+1) ≤ t.card) :
    rayRate s u 3 ≤ rayRate t u 3 + 25*(1/2:ℝ)^k :=
  (h.rate_upper 3).1.trans (h.flip.four_sum ht hk hn)


end
end Granvik
