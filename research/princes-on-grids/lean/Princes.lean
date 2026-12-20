import Repairs
import Small
import Obstructions

open Princes

/-- Among rectangular grids with at least two rows and at least as many columns,
exactly the 2 × 2 and 2 × 4 grids lack an irregular dominating labelling. -/
theorem princes (N n : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) :
    Solvable N n ↔ ¬ (N = 2 ∧ n = 2) ∧ ¬ (N = 4 ∧ n = 2) := by
  constructor
  · intro h
    constructor
    · rintro ⟨rfl, rfl⟩
      exact no_two h
    · rintro ⟨rfl, rfl⟩
      exact no_four h
  · rintro ⟨h₂, h₄⟩
    by_cases long : 2 * ((n + 1) / 2) + 4 ≤ N
    · apply realize (pattern_compatible (((n : ℤ) + 1) / 2) ((N : ℤ) / 2))
      apply wide <;> omega
    · by_cases big : 8 ≤ (n + 1) / 2
      · exact large hN big (by omega)
      · exact small hn hN (by omega) (by omega) h₂ h₄

#print axioms princes
