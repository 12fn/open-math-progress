import Small
import Mathlib.Algebra.Field.MinimalAxioms
namespace Plane.Q3
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

instance prime : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
abbrev K := ZMod 3
def enum : List K := [0, 1, 2]
def coord (x : K) := x.val

def index : S K → ℕ
  | .inl (x,y) => coord x * 3 + coord y
  | .inr (some a) => 9 + coord a
  | .inr none => 12
def pts : List (Fin 5) := [0, 1, 1, 4, 3, 0, 3, 2, 0, 0, 0, 0, 0]
def lns : List (Fin 5) := [1, 2, 4, 4, 3, 4, 4, 2, 2, 3, 2, 1, 3]
def colour : S K ⊕ S K → Fin 5
  | .inl v => pts.getD (index v) 0
  | .inr v => lns.getD (index v) 0
theorem upper : HasNL (@adj K _) 5 := by
  apply certified enum _ colour
  all_goals decide +kernel
#print axioms Plane.Q3.upper
end Plane.Q3
