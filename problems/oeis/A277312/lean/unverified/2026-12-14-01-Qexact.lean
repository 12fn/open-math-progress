import Qsize
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


theorem candidates_exact {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    belowSquare p = (candidates p).filter fun k => k < p^2 ∧ k - carmichael k = p := by
  ext k
  simp only [belowSquare,mem_filter,mem_range]
  exact ⟨fun h => ⟨candidates_complete hp hp2 h.1 h.2,h⟩,And.right⟩

theorem belowSquare_bound {j : ℕ} (hj : 0 < j) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → 2 < p → (belowSquare p).card^(5*j) ≤ B*(2*p)^(3*j+11) := by
  obtain ⟨B,hB⟩ := candidates_bound hj
  refine ⟨B,fun p hp hp2 => ?_⟩
  rw [candidates_exact hp hp2]
  exact (Nat.pow_le_pow_left (card_filter_le ..) _).trans (hB p hp.pos)

theorem main_of_candidates
    (h : ∀ N : ℕ, ∃ p > N, p.Prime ∧ ∀ k ∈ candidates p, k < p^2 → k - carmichael k ≠ p) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨M,hM⟩ := witness_if_finite hf
  obtain ⟨p,hp,hpr,hn⟩ := h (M+2)
  obtain ⟨k,hk,he⟩ := hM p (by omega) hpr
  exact hn k (candidates_complete hpr (by omega) hk he) hk he
#print axioms belowSquare_bound
#print axioms main_of_candidates
end OMA.A277312
