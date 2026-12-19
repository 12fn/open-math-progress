import Small
import Mathlib.Algebra.Field.MinimalAxioms
namespace Plane.Q5
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

instance prime : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
abbrev K := ZMod 5
def enum : List K := [0, 1, 2, 3, 4]
def coord (x : K) := x.val

def index : S K → ℕ
  | .inl (x,y) => coord x * 5 + coord y
  | .inr (some a) => 25 + coord a
  | .inr none => 30
def pts : List (Fin 6) := [1, 4, 4, 0, 2, 5, 4, 0, 5, 5, 5, 5, 5, 0, 5, 1, 2, 5, 5, 4, 0, 5, 4, 5, 3, 5, 2, 1, 5, 5, 0]
def lns : List (Fin 6) := [2, 1, 3, 2, 3, 0, 3, 1, 3, 3, 3, 3, 2, 3, 0, 3, 3, 1, 1, 0, 3, 4, 2, 0, 3, 5, 3, 4, 3, 2, 4]
def colour : S K ⊕ S K → Fin 6
  | .inl v => pts.getD (index v) 0
  | .inr v => lns.getD (index v) 0
theorem upper : HasNL (@adj K _) 6 := by
  apply certified enum _ colour
  all_goals decide +kernel
#print axioms Plane.Q5.upper
end Plane.Q5
