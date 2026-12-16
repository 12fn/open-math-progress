import Tcore
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open scoped Classical in
noncomputable def rowMisses (R Y : ℕ) :=
  (Nat.primesLE (Y/2)).filter fun p => scale p = R ∧ ¬ RowTest R p

theorem main_of_rows
    (h : ∃ C : ℝ, 0 < C ∧ ∃ᶠ R : ℕ in atTop, ∃ Y : ℕ,
      sizeR (R-1) ≤ Y ∧ Y ≤ sizeR R ∧
      (Y:ℝ) < C * (R:ℝ)^2 * Real.log (sizeR R) * (rowMisses R Y).card) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  classical
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨s,hs,ha⟩ := rowTest_of_finite hf
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨R,⟨Y,hy,hY,hh⟩,hb,he⟩ := (h.and_eventually (ha.and (hs C hc))).exists
  have ht : rowMisses R Y ⊆ s R Y := by
    intro p hp
    obtain ⟨hpr,hsc,hn⟩ := mem_filter.mp hp
    obtain ⟨hpY,hp⟩ := Nat.mem_primesLE.mp hpr
    exact of_not_not fun hout => hn (hb p hp hsc Y (by omega : 2*p ≤ Y) hY hout)
  have hl := log_nat_nonneg (sizeR R)
  exact hh.not_ge ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ht))
    (by positivity)).trans (he Y hy hY))
#print axioms main_of_rows
end OMA.A277312
