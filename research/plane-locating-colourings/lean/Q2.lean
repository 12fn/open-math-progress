import Small
import Mathlib.Algebra.Field.MinimalAxioms
namespace Plane.Q2
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

instance prime : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
abbrev K := ZMod 2
def enum : List K := [0, 1]
def coord (x : K) := x.val

def index : S K → ℕ
  | .inl (x,y) => coord x * 2 + coord y
  | .inr (some a) => 4 + coord a
  | .inr none => 6
def pts : List (Fin 5) := [2, 4, 1, 2, 2, 3, 2]
def lns : List (Fin 5) := [4, 3, 1, 0, 1, 0, 0]
def colour : S K ⊕ S K → Fin 5
  | .inl v => pts.getD (index v) 0
  | .inr v => lns.getD (index v) 0
theorem upper : HasNL (@adj K _) 5 := by
  apply certified enum _ colour
  all_goals decide +kernel
#print axioms Plane.Q2.upper
end Plane.Q2
