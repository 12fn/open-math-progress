import Mathlib.Algebra.BigOperators.Fin
import Defs
import Mathlib.Tactic.FieldSimp

namespace Plane
open Complex
open scoped ComplexConjugate
noncomputable section

abbrev Pair (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)
variable {n : ℕ}

def minor (x : Pair n) (i j : Fin n) : ℂ := x.1 i * x.2 j - x.1 j * x.2 i

def minors4 (x : Pair 4) : V4 :=
  ![minor x 0 1, minor x 0 2, minor x 0 3, minor x 1 2, minor x 1 3, minor x 2 3]

def minors5 (x : Pair 5) : V5 :=
  ![minor x 0 1, minor x 0 2, minor x 0 3, minor x 0 4, minor x 1 2, minor x 1 3,
    minor x 1 4, minor x 2 3, minor x 2 4, minor x 3 4]

def columns4 (v : V4) : Pair 4 :=
  (![1,0,-v 3/v 0,-v 4/v 0],![0,v 0,v 1,v 2])
def columns5 (v : V5) : Pair 5 :=
  (![1,0,-v 4/v 0,-v 5/v 0,-v 6/v 0],![0,v 0,v 1,v 2,v 3])

theorem lift4 (v : V4) (hv : simple4 v) : minors4 (columns4 v) = v := by
  obtain ⟨hp,hq⟩ := hv
  funext i
  fin_cases i <;> simp [minors4,columns4,minor,Matrix.cons_val] <;> field_simp
  all_goals linear_combination -hq

theorem lift5 (v : V5) (hv : simple5 v) : minors5 (columns5 v) = v := by
  obtain ⟨hp,hq,hr,hs⟩ := hv
  funext i
  fin_cases i <;> simp [minors5,columns5,minor,Matrix.cons_val] <;> field_simp
  all_goals first | linear_combination -hq | linear_combination -hr | linear_combination -hs

def dot (v w : Fin n → ℂ) : ℂ := ∑ i, conj (v i) * w i

def crossDet (x y : Pair n) : ℂ :=
  dot x.1 y.1 * dot x.2 y.2 - dot x.1 y.2 * dot x.2 y.1

set_option maxHeartbeats 2000000 in
theorem cb4 (x y : Pair 4) : crossDet x y = prod4 (minors4 x) (minors4 y) := by
  simp [crossDet,dot,Fin.sum_univ_succ,prod4,minors4,minor,Matrix.cons_val]
  ring

set_option maxHeartbeats 2000000 in
theorem cb5 (x y : Pair 5) : crossDet x y = prod5 (minors5 x) (minors5 y) := by
  simp [crossDet,dot,Fin.sum_univ_succ,prod5,B0,B1,B2,minors5,minor,Matrix.cons_val]
  ring

def Realized (n : ℕ) (α : Type) (r : ℝ) : Prop :=
  ∃ (d : ℝ) (A : α → Pair n), 0 < d ∧
    (∀ i, crossDet (A i) (A i) = ((d * (r*(1+Real.sqrt 3)-1) : ℝ) : ℂ)) ∧
    ∀ i j, i ≠ j → normSq (crossDet (A i) (A j)) = d^2

end
end Plane
