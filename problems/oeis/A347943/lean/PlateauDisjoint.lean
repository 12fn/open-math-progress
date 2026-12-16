import NoConsecutive
import PlateauFormula
namespace OMA.S_oeis_a347943

lemma shiftedCounts_disjoint {n : ℕ} (hn : 8 < n) :
    shiftedCount 1 n = 0 ∨ shiftedCount 2 n = 0 := by
  by_contra h
  push_neg at h
  have h1 := Finset.card_pos.mp (Nat.pos_of_ne_zero h.1)
  have h2 := Finset.card_pos.mp (Nat.pos_of_ne_zero h.2)
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  obtain ⟨_, hi⟩ := Finset.mem_filter.mp hi
  obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
  have hq8 : q 8 = 6 := by rw [q_eq_countRec]; decide
  have hjl : 8 ≤ j := by
    by_contra h
    have := q_monotone (show j ≤ 8 by omega)
    rw [hq8] at this
    omega
  exact no_consecutive_q hjl (by omega : q j+1=q i)

lemma shiftedCounts_product_zero {n : ℕ} (hn : 8 < n) :
    shiftedCount 1 n * shiftedCount 2 n = 0 :=
  Nat.mul_eq_zero.mpr (shiftedCounts_disjoint hn)
end OMA.S_oeis_a347943
