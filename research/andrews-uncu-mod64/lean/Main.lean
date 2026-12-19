import Eta

namespace AndrewsUncu
open Finset

/-- Characteristic-zero input. In §3 only the four indices congruent to m
    occur. This version permits arbitrary c. The first 48 equations force
    the other coefficients to be zero by the triangular leading terms. -/
def ExactBound : Prop :=
  ∀ m : ℕ, relevant m → ∀ c : ℕ → ℤ,
    (∀ n : ℕ, 0 < n → n ≤ 48 → D m n = ∑ i ∈ range 48, c (i+1) * P (i+1) n) →
      ∀ n : ℕ, 0 < n → D m n = ∑ i ∈ range 48, c (i+1) * P (i+1) n

lemma interpolate (m k : ℕ) :
    ∃ c : ℕ → ℤ, ∀ n : ℕ, 0 < n → n ≤ k →
      D m n = ∑ i ∈ range k, c (i+1) * P (i+1) n := by
  induction k with
  | zero => exact ⟨fun _ => 0, by intros; omega⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    let z := D m (k+1) - ∑ i ∈ range k, c (i+1) * P (i+1) (k+1)
    let b (j : ℕ) := if j = k+1 then z else c j
    refine ⟨b, ?_⟩
    intro n hn hk
    rw [sum_range_succ]
    have e : ∑ i ∈ range k, b (i+1) * P (i+1) n =
             ∑ i ∈ range k, c (i+1) * P (i+1) n := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [show b (i+1) = c (i+1) from if_neg (by omega)]
    rw [e, show b (k+1) = z from if_pos rfl]
    by_cases h : n = k+1
    · subst n
      rw [diagonal, mul_one, add_sub_cancel]
    · have hz : P (k+1) n = 0 := if_neg (by omega)
      rw [hz, mul_zero, add_zero]
      exact hc n hn (by omega)

theorem expansion_of_exactBound (h : ExactBound) : EtaExpansion := by
  intro m hm
  obtain ⟨c, hc⟩ := interpolate m 48
  exact ⟨c, h m hm c hc⟩

theorem from_exactBound (h : ExactBound) : RowBound :=
  rowBound_of_expansion (expansion_of_exactBound h)

theorem all_three (h : ExactBound) :
    (∀ n k r : ℕ, 1 ≤ r → r ≤ 10 →
      EO (2*11^(2*k+2)*n + 2*11^(2*k+1)*r + (11^(2*k+2)-1)/6) ≡ 0 [MOD 16]) ∧
    (∀ n k p r : ℕ, Nat.Prime p → 3 < p → p % 4 = 3 → 1 ≤ r → r ≤ p-1 →
      EO (2*p^(2*k+2)*n + 2*p^(2*k+1)*r + (p^(2*k+2)-1)/6) ≡ 0 [MOD 64]) ∧
    (∀ n k p : ℕ, Nat.Prime p → 3 < p → p % 4 = 3 →
      EO (2*p^(2*k)*n + (p^(2*k)-1)/6) ≡ (p^2+3*p+3)^k * EO (2*n) [MOD 64]) :=
  ⟨conjecture_6_1 (from_exactBound h), conjecture_6_2 (from_exactBound h),
    conjecture_6_3 (from_exactBound h)⟩

#print axioms from_exactBound
#print axioms all_three
end AndrewsUncu
