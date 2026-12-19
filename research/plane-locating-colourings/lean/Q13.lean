import Small
import Mathlib.Algebra.Field.MinimalAxioms
namespace Plane.Q13
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

instance prime : Fact (Nat.Prime 13) := ⟨by decide +kernel⟩
abbrev K := ZMod 13
def enum : List K := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def coord (x : K) := x.val

def index : S K → ℕ
  | .inl (x,y) => coord x * 13 + coord y
  | .inr (some a) => 169 + coord a
  | .inr none => 182
def pts : List (Fin 10) := [3, 3, 3, 3, 8, 8, 3, 9, 6, 3, 1, 9, 6, 2, 7, 4, 9, 3, 4, 1, 5, 5, 8, 3, 8, 9, 7, 3, 8, 4, 0, 3, 6, 7, 3, 7, 3, 8, 8, 9, 5, 8, 3, 3, 3, 3, 2, 9, 3, 3, 9, 3, 9, 3, 6, 8, 9, 5, 6, 6, 8, 9, 5, 9, 8, 9, 3, 8, 9, 3, 9, 9, 9, 3, 7, 2, 3, 3, 3, 3, 9, 4, 9, 6, 4, 7, 9, 3, 1, 3, 9, 9, 3, 0, 8, 9, 3, 5, 2, 5, 4, 6, 9, 5, 3, 8, 7, 3, 7, 9, 9, 3, 9, 3, 6, 3, 5, 0, 3, 4, 8, 3, 8, 3, 9, 3, 2, 1, 9, 8, 7, 8, 9, 3, 3, 9, 6, 6, 9, 9, 2, 3, 7, 5, 4, 9, 2, 9, 8, 9, 3, 0, 3, 4, 4, 9, 3, 6, 8, 9, 9, 4, 4, 9, 3, 1, 3, 6, 3, 3, 7, 9, 4, 2, 9, 3, 3, 1, 9, 9, 9, 3, 2]
def lns : List (Fin 10) := [6, 4, 0, 9, 0, 4, 0, 7, 7, 1, 1, 1, 0, 1, 0, 0, 5, 1, 5, 0, 2, 0, 3, 9, 8, 0, 1, 2, 0, 0, 1, 1, 0, 1, 3, 7, 8, 2, 8, 1, 7, 1, 0, 5, 5, 1, 6, 6, 2, 2, 0, 2, 7, 0, 1, 6, 1, 3, 1, 7, 0, 4, 1, 4, 0, 7, 1, 1, 6, 1, 1, 2, 5, 1, 5, 4, 1, 4, 6, 7, 2, 5, 8, 0, 4, 5, 4, 9, 0, 8, 2, 8, 5, 0, 4, 1, 8, 2, 0, 1, 1, 2, 1, 0, 0, 0, 2, 0, 5, 0, 7, 5, 0, 0, 0, 6, 9, 1, 1, 1, 3, 1, 8, 0, 0, 0, 6, 1, 1, 0, 5, 4, 2, 4, 8, 2, 1, 5, 1, 3, 0, 5, 4, 1, 7, 2, 7, 2, 7, 3, 0, 1, 1, 6, 0, 1, 0, 5, 1, 0, 9, 0, 4, 8, 0, 0, 7, 1, 1, 0, 0, 9, 1, 7, 1, 0, 1, 0, 5, 0, 1, 7, 8]
def colour : S K ⊕ S K → Fin 10
  | .inl v => pts.getD (index v) 0
  | .inr v => lns.getD (index v) 0
theorem upper : HasNL (@adj K _) 10 := by
  apply certified enum _ colour
  all_goals decide +kernel
#print axioms Plane.Q13.upper
end Plane.Q13
