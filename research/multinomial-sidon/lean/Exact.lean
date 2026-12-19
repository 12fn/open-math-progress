import Upper
import Mathlib.Order.Bounds.Defs

namespace Huber

/-- The maximum size in the paper, expressed without choosing a default
value for the maximum of an empty set of sizes. -/
def maximumSize (n k : ℕ) : Prop := IsGreatest {r : ℕ | lower n r} k

theorem maximum_of_bounds {n k : ℕ} (lo : lower n k)
    (hi : ∀ A : Finset ℕ, (∀ x ∈ A, coefficient n x) → sidon A → A.card ≤ k) :
    maximumSize n k := by
  refine ⟨lo, ?_⟩
  rintro r ⟨A, rfl, sub, h⟩
  exact hi A sub h

/-- Equality of two distinct positive differences is exactly the
obstruction tested by the independent lower checker. -/
def uniqueGaps (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ a ∈ A, ∀ z ∈ A,
    x < y → a < z → y - x = z - a → x = a ∧ y = z

theorem sidon_iff_uniqueGaps (A : Finset ℕ) : sidon A ↔ uniqueGaps A := by
  constructor
  · intro sid x hx y hy a ha z hz hxy haz h
    rcases lt_trichotomy x a with l|e|r
    · rcases le_total a y with h1|h2
      · have := sid x hx z hz a ha y hy (by omega) h1 (by omega)
        omega
      · have := sid x hx z hz y hy a ha (by omega) h2 (by omega)
        omega
    · omega
    · rcases le_total x z with h1|h2
      · have := sid a ha y hy x hx z hz (by omega) h1 (by omega)
        omega
      · have := sid a ha y hy z hz x hx (by omega) h2 (by omega)
        omega
  · intro gaps x hx z hz a ha y hy hxz hay h
    rcases lt_trichotomy x a with l|e|r
    · have := gaps x hx y hy a ha z hz (by omega) (by omega) (by omega)
      omega
    · omega
    · have := gaps a ha z hz x hx y hy (by omega) (by omega) (by omega)
      omega

#print axioms maximum_of_bounds
#print axioms sidon_iff_uniqueGaps

end Huber
