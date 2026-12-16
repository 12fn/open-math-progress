import Mcriterion
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open scoped Classical in
noncomputable def misses (R Y : ℕ) :=
  (Nat.primesLE (Y/2)).filter fun p => scale p = R ∧ ¬ Pattern R p

theorem main_of_blocks
    (h : ∃ C : ℝ, 0 < C ∧ ∃ᶠ R : ℕ in atTop, ∃ Y : ℕ,
      sizeR (R-1) ≤ Y ∧ Y ≤ sizeR R ∧
      (Y:ℝ) < C * (R:ℝ)^2 * Real.log (sizeR R) * (misses R Y).card) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  classical
  apply main_of_pattern
  rintro ⟨s,hs,ha⟩
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨R,⟨Y,hy,hY,hh⟩,hb,he⟩ := (h.and_eventually (ha.and (hs C hc))).exists
  have ht : misses R Y ⊆ s R Y := by
    intro p hp
    obtain ⟨hpr,hsc,hn⟩ := mem_filter.mp hp
    obtain ⟨hpY,hp⟩ := Nat.mem_primesLE.mp hpr
    exact of_not_not fun hout => hn (hb p hp hsc Y
      (by omega : 2*p ≤ Y) hY hout)
  have hl := log_nat_nonneg (sizeR R)
  exact hh.not_ge ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ht))
    (by positivity)).trans (he Y hy hY))
#print axioms main_of_blocks
end OMA.A277312
