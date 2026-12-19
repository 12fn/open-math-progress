import Small
import Mathlib.Algebra.Field.MinimalAxioms
namespace Plane.Q8
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def K := Fin 8
def coord (x : K) : ℕ := (x : Fin 8).val
instance : DecidableEq K := inferInstanceAs (DecidableEq (Fin 8))
instance : Fintype K := inferInstanceAs (Fintype (Fin 8))
instance : Zero K := ⟨(0 : Fin 8)⟩
instance : One K := ⟨(1 : Fin 8)⟩
def lookup (xs : List (Fin 8)) (i : ℕ) : K := xs.getD i 0
instance : Add K := ⟨fun x y => lookup [0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 3, 2, 5, 4, 7, 6, 2, 3, 0, 1, 6, 7, 4, 5, 3, 2, 1, 0, 7, 6, 5, 4, 4, 5, 6, 7, 0, 1, 2, 3, 5, 4, 7, 6, 1, 0, 3, 2, 6, 7, 4, 5, 2, 3, 0, 1, 7, 6, 5, 4, 3, 2, 1, 0] (coord x * 8 + coord y)⟩
instance : Mul K := ⟨fun x y => lookup [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 2, 4, 6, 3, 1, 7, 5, 0, 3, 6, 5, 7, 4, 1, 2, 0, 4, 3, 7, 6, 2, 5, 1, 0, 5, 1, 4, 2, 7, 3, 6, 0, 6, 7, 1, 5, 3, 2, 4, 0, 7, 5, 2, 1, 6, 4, 3] (coord x * 8 + coord y)⟩
instance : Neg K := ⟨fun x => lookup [0, 1, 2, 3, 4, 5, 6, 7] (coord x)⟩
instance : Inv K := ⟨fun x => lookup [0, 1, 5, 6, 7, 2, 3, 4] (coord x)⟩
instance field : Field K := by
  apply Field.ofMinimalAxioms K
  all_goals decide +kernel
def enum : List K := List.finRange 8
theorem order : Fintype.card K = 8 := by
  exact Fintype.card_fin 8
#print axioms Plane.Q8.field

def index : S K → ℕ
  | .inl (x,y) => coord x * 8 + coord y
  | .inr (some a) => 64 + coord a
  | .inr none => 72
def pts : List (Fin 8) := [5, 6, 7, 4, 4, 5, 5, 6, 5, 5, 7, 5, 0, 4, 0, 0, 4, 5, 5, 6, 5, 5, 5, 5, 5, 7, 6, 5, 3, 7, 5, 6, 5, 6, 1, 7, 0, 5, 4, 4, 5, 4, 5, 5, 6, 1, 5, 4, 4, 3, 4, 6, 6, 1, 7, 5, 6, 3, 6, 5, 0, 5, 5, 3, 5, 3, 7, 5, 5, 5, 3, 2, 1]
def lns : List (Fin 8) := [2, 2, 0, 3, 2, 3, 1, 1, 2, 2, 1, 2, 2, 7, 6, 2, 2, 4, 4, 2, 5, 3, 6, 1, 0, 2, 2, 7, 2, 7, 2, 2, 2, 7, 2, 2, 2, 2, 4, 0, 2, 1, 2, 3, 1, 3, 2, 2, 2, 4, 1, 7, 2, 2, 0, 0, 7, 3, 0, 3, 6, 1, 1, 1, 2, 6, 3, 2, 3, 2, 0, 4, 6]
def colour : S K ⊕ S K → Fin 8
  | .inl v => pts.getD (index v) 0
  | .inr v => lns.getD (index v) 0
theorem upper : HasNL (@adj K _) 8 := by
  apply certified enum _ colour
  all_goals decide +kernel
#print axioms Plane.Q8.upper
end Plane.Q8
