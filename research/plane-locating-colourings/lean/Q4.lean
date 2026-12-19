import Small
import Mathlib.Algebra.Field.MinimalAxioms
namespace Plane.Q4
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def K := Fin 4
def coord (x : K) : ℕ := (x : Fin 4).val
instance : DecidableEq K := inferInstanceAs (DecidableEq (Fin 4))
instance : Fintype K := inferInstanceAs (Fintype (Fin 4))
instance : Zero K := ⟨(0 : Fin 4)⟩
instance : One K := ⟨(1 : Fin 4)⟩
def lookup (xs : List (Fin 4)) (i : ℕ) : K := xs.getD i 0
instance : Add K := ⟨fun x y => lookup [0, 1, 2, 3, 1, 0, 3, 2, 2, 3, 0, 1, 3, 2, 1, 0] (coord x * 4 + coord y)⟩
instance : Mul K := ⟨fun x y => lookup [0, 0, 0, 0, 0, 1, 2, 3, 0, 2, 3, 1, 0, 3, 1, 2] (coord x * 4 + coord y)⟩
instance : Neg K := ⟨fun x => lookup [0, 1, 2, 3] (coord x)⟩
instance : Inv K := ⟨fun x => lookup [0, 1, 3, 2] (coord x)⟩
instance field : Field K := by
  apply Field.ofMinimalAxioms K
  all_goals decide +kernel
def enum : List K := List.finRange 4
theorem order : Fintype.card K = 4 := by
  exact Fintype.card_fin 4
#print axioms Plane.Q4.field

def index : S K → ℕ
  | .inl (x,y) => coord x * 4 + coord y
  | .inr (some a) => 16 + coord a
  | .inr none => 20
def pts : List (Fin 6) := [0, 1, 0, 1, 5, 5, 3, 3, 5, 1, 3, 5, 1, 0, 5, 5, 5, 3, 2, 1, 4]
def lns : List (Fin 6) := [4, 2, 4, 2, 1, 0, 2, 4, 1, 5, 3, 4, 2, 4, 3, 4, 5, 0, 2, 3, 0]
def colour : S K ⊕ S K → Fin 6
  | .inl v => pts.getD (index v) 0
  | .inr v => lns.getD (index v) 0
theorem upper : HasNL (@adj K _) 6 := by
  apply certified enum _ colour
  all_goals decide +kernel
#print axioms Plane.Q4.upper
end Plane.Q4
