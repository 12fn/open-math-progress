import Small
import Mathlib.Algebra.Field.MinimalAxioms
namespace Plane.Q9
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def K := Fin 9
def coord (x : K) : ℕ := (x : Fin 9).val
instance : DecidableEq K := inferInstanceAs (DecidableEq (Fin 9))
instance : Fintype K := inferInstanceAs (Fintype (Fin 9))
instance : Zero K := ⟨(0 : Fin 9)⟩
instance : One K := ⟨(1 : Fin 9)⟩
def lookup (xs : List (Fin 9)) (i : ℕ) : K := xs.getD i 0
instance : Add K := ⟨fun x y => lookup [0, 1, 2, 3, 4, 5, 6, 7, 8, 1, 2, 0, 4, 5, 3, 7, 8, 6, 2, 0, 1, 5, 3, 4, 8, 6, 7, 3, 4, 5, 6, 7, 8, 0, 1, 2, 4, 5, 3, 7, 8, 6, 1, 2, 0, 5, 3, 4, 8, 6, 7, 2, 0, 1, 6, 7, 8, 0, 1, 2, 3, 4, 5, 7, 8, 6, 1, 2, 0, 4, 5, 3, 8, 6, 7, 2, 0, 1, 5, 3, 4] (coord x * 9 + coord y)⟩
instance : Mul K := ⟨fun x y => lookup [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 2, 1, 6, 8, 7, 3, 5, 4, 0, 3, 6, 2, 5, 8, 1, 4, 7, 0, 4, 8, 5, 6, 1, 7, 2, 3, 0, 5, 7, 8, 1, 3, 4, 6, 2, 0, 6, 3, 1, 7, 4, 2, 8, 5, 0, 7, 5, 4, 2, 6, 8, 3, 1, 0, 8, 4, 7, 3, 2, 5, 1, 6] (coord x * 9 + coord y)⟩
instance : Neg K := ⟨fun x => lookup [0, 2, 1, 6, 8, 7, 3, 5, 4] (coord x)⟩
instance : Inv K := ⟨fun x => lookup [0, 1, 2, 6, 5, 4, 3, 8, 7] (coord x)⟩
instance field : Field K := by
  apply Field.ofMinimalAxioms K
  all_goals decide +kernel
def enum : List K := List.finRange 9
theorem order : Fintype.card K = 9 := by
  exact Fintype.card_fin 9
#print axioms Plane.Q9.field

def index : S K → ℕ
  | .inl (x,y) => coord x * 9 + coord y
  | .inr (some a) => 81 + coord a
  | .inr none => 90
def pts : List (Fin 8) := [0, 0, 0, 0, 1, 6, 0, 0, 0, 7, 5, 7, 7, 3, 4, 4, 6, 3, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 7, 7, 3, 6, 0, 0, 6, 1, 4, 0, 5, 0, 0, 7, 3, 4, 6, 1, 7, 5, 6, 5, 1, 0, 0, 0, 0, 0, 0, 3, 0, 7, 0, 2, 4, 6, 5, 1, 3, 3, 6, 0, 0, 0, 7, 1, 0, 7, 0, 7, 0, 0, 3, 3, 5, 5, 0, 0, 0, 3, 0, 0, 3]
def lns : List (Fin 8) := [2, 4, 6, 1, 2, 5, 2, 5, 4, 2, 2, 1, 1, 2, 2, 2, 4, 2, 2, 6, 4, 2, 3, 3, 3, 2, 6, 2, 2, 2, 4, 1, 3, 7, 5, 2, 6, 3, 7, 2, 6, 2, 2, 2, 2, 2, 7, 1, 5, 4, 1, 4, 2, 2, 1, 2, 4, 2, 5, 2, 5, 2, 7, 2, 1, 6, 4, 2, 6, 2, 3, 3, 1, 5, 2, 2, 2, 2, 2, 7, 2, 2, 0, 7, 4, 1, 4, 6, 2, 2, 7]
def colour : S K ⊕ S K → Fin 8
  | .inl v => pts.getD (index v) 0
  | .inr v => lns.getD (index v) 0
theorem upper : HasNL (@adj K _) 8 := by
  apply certified enum _ colour
  all_goals decide +kernel
#print axioms Plane.Q9.upper
end Plane.Q9
