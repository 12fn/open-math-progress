import Sphere
namespace Fullerene

-- A transposition at one pole keeps its degree and neighbour set,
-- but breaks the triangular rotations.
def damaged (i : Nat) : List Nat :=
  if i = 0 then [4,5,3,2,1] else R 13 i

theorem reject_change :
    (∀ i < 14, Valid (R 13) 14 i) ∧ ¬(∀ i < 14, Valid damaged 14 i) := by
  decide +kernel

#print axioms reject_change
end Fullerene
