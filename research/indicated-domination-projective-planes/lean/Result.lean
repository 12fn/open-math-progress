import Small
import Fano
open Finset
namespace Indicated
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {q : ℕ}

/-- The indicated domination number of the incidence graph equals n. -/
def Value (D : Plane A B q) (n : ℕ) : Prop :=
  D.Wins univ univ n ∧ ∀ k, D.Wins univ univ k → n ≤ k

theorem larger_orders (D : Plane A B q) (hq : 3 ≤ q) : Value D (q^2+q+1) := by
  rw [sq]
  by_cases h : q = 3
  · subst q
    refine ⟨Order3.upper D,fun k hk => ?_⟩
    simpa [D.points,v] using hk.lower
  · exact D.exact_value (by omega)

theorem classification (D : Plane A B q) (hq : 2 ≤ q) :
    Value D (if q = 2 then q^2+q+2 else q^2+q+1) := by
  split
  · subst q
    exact ⟨Order2.upper D, fun _ => Plane.fano_lower⟩
  · exact larger_orders D (by omega)

theorem extra_turn_iff (D : Plane A B q) (hq : 2 ≤ q) :
    Value D (q^2+q+2) ↔ q = 2 := by
  constructor
  · intro h
    by_contra ne
    have := h.2 _ (larger_orders D (by omega)).1
    omega
  · intro h
    simpa [h] using classification D hq
end Indicated
#print axioms Indicated.larger_orders
#print axioms Indicated.classification
#print axioms Indicated.extra_turn_iff
