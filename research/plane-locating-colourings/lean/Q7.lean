import Small
import Mathlib.Algebra.Field.MinimalAxioms
namespace Plane.Q7
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

instance prime : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
abbrev K := ZMod 7
def enum : List K := [0, 1, 2, 3, 4, 5, 6]
def coord (x : K) := x.val

def index : S K → ℕ
  | .inl (x,y) => coord x * 7 + coord y
  | .inr (some a) => 49 + coord a
  | .inr none => 56
def pts : List (Fin 7) := [4, 3, 6, 5, 6, 5, 3, 6, 5, 6, 2, 2, 5, 5, 5, 0, 5, 1, 6, 1, 5, 0, 6, 5, 2, 3, 5, 5, 3, 5, 2, 3, 3, 2, 5, 1, 5, 0, 5, 5, 5, 0, 6, 4, 5, 6, 1, 3, 5, 5, 1, 5, 0, 5, 1, 5, 5]
def lns : List (Fin 7) := [2, 4, 0, 4, 0, 3, 1, 6, 2, 4, 3, 4, 0, 5, 0, 4, 4, 4, 6, 0, 4, 6, 4, 1, 3, 4, 4, 4, 1, 6, 0, 4, 4, 4, 4, 0, 6, 4, 4, 6, 3, 2, 2, 4, 4, 4, 2, 3, 2, 1, 4, 4, 1, 4, 2, 2, 4]
def colour : S K ⊕ S K → Fin 7
  | .inl v => pts.getD (index v) 0
  | .inr v => lns.getD (index v) 0
theorem upper : HasNL (@adj K _) 7 := by
  apply certified enum _ colour
  all_goals decide +kernel
#print axioms Plane.Q7.upper
end Plane.Q7
