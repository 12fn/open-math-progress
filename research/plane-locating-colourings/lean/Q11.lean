import Small
import Mathlib.Algebra.Field.MinimalAxioms
namespace Plane.Q11
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

instance prime : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
abbrev K := ZMod 11
def enum : List K := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def coord (x : K) := x.val

def index : S K → ℕ
  | .inl (x,y) => coord x * 11 + coord y
  | .inr (some a) => 121 + coord a
  | .inr none => 132
def pts : List (Fin 9) := [8, 4, 7, 8, 6, 3, 6, 4, 2, 1, 5, 5, 6, 4, 4, 6, 7, 0, 7, 4, 1, 8, 0, 3, 4, 4, 4, 2, 4, 4, 3, 7, 6, 2, 4, 5, 0, 4, 7, 4, 4, 7, 4, 7, 3, 5, 0, 4, 4, 3, 3, 7, 8, 4, 5, 4, 4, 4, 4, 4, 8, 3, 4, 3, 3, 4, 1, 3, 4, 4, 4, 8, 8, 5, 4, 4, 6, 3, 3, 4, 3, 3, 0, 4, 4, 3, 0, 8, 3, 7, 4, 3, 4, 6, 0, 4, 5, 2, 0, 0, 4, 3, 8, 4, 0, 1, 6, 4, 5, 5, 4, 6, 5, 4, 3, 7, 3, 4, 4, 3, 4, 7, 7, 4, 3, 4, 6, 4, 4, 6, 7, 0, 4]
def lns : List (Fin 9) := [6, 2, 8, 1, 3, 5, 1, 2, 5, 2, 2, 1, 1, 2, 0, 1, 1, 2, 0, 1, 8, 0, 2, 2, 2, 1, 2, 7, 1, 1, 2, 1, 1, 7, 1, 0, 8, 0, 2, 1, 4, 2, 5, 2, 5, 7, 0, 1, 2, 2, 2, 1, 2, 1, 6, 2, 2, 2, 7, 1, 1, 2, 2, 7, 0, 8, 2, 1, 0, 3, 2, 2, 1, 1, 2, 1, 5, 2, 1, 2, 3, 1, 1, 1, 7, 2, 6, 3, 7, 2, 3, 1, 2, 2, 2, 2, 1, 0, 2, 2, 3, 6, 6, 6, 0, 2, 1, 1, 2, 6, 4, 2, 2, 1, 1, 5, 2, 5, 1, 1, 7, 0, 2, 8, 1, 1, 2, 2, 2, 8, 2, 8, 5]
def colour : S K ⊕ S K → Fin 9
  | .inl v => pts.getD (index v) 0
  | .inr v => lns.getD (index v) 0
theorem upper : HasNL (@adj K _) 9 := by
  apply certified enum _ colour
  all_goals decide +kernel
#print axioms Plane.Q11.upper
end Plane.Q11
