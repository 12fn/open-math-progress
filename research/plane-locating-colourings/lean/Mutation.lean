import Q7
namespace Plane.Q7
-- Set the colour of (0,0) equal to that of the horizontal line through it.
def corrupted : S K ⊕ S K → Fin 7
  | .inl v => if index v = 0 then lns.getD 0 0 else pts.getD (index v) 0
  | .inr v => lns.getD (index v) 0
theorem rejects : (vertices enum).all (good enum corrupted) = false := by
  decide +kernel
#print axioms Plane.Q7.rejects
end Plane.Q7
