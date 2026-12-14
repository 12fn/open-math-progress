import Mathlib
namespace A264946Proof
open scoped BigOperators

variable {K : Type*} [CommSemiring K]

def rowState (x y z : K) : ℕ → Fin 3 → K
  | 0 => ![x,y,z]
  | n+1 => ![x*(rowState x y z n 1 + rowState x y z n 2),
      y*(rowState x y z n 0 + rowState x y z n 2),
      z*(rowState x y z n 0 + rowState x y z n 1)]

def rowTotal (x y z : K) (n : ℕ) : K := ∑ c, rowState x y z n c

theorem rowState_three (x y z : K) (n : ℕ) (c : Fin 3) :
    rowState x y z (n+3) c =
      (x*y+y*z+z*x)*rowState x y z (n+1) c + 2*(x*y*z)*rowState x y z n c := by
  fin_cases c <;> simp [rowState] <;> ring

theorem rowTotal_three (x y z : K) (n : ℕ) :
    rowTotal x y z (n+3) =
      (x*y+y*z+z*x)*rowTotal x y z (n+1) + 2*(x*y*z)*rowTotal x y z n := by
  simp only [rowTotal, rowState_three, Finset.sum_add_distrib, Finset.mul_sum]

theorem rowTotal_zero (x y z : K) : rowTotal x y z 0 = x+y+z := by
  simp [rowTotal, rowState, Fin.sum_univ_succ]

theorem rowTotal_one (x y z : K) : rowTotal x y z 1 = 2*(x*y+y*z+z*x) := by
  simp [rowTotal, rowState, Fin.sum_univ_succ]
  ring

theorem rowTotal_two (x y z : K) :
    rowTotal x y z 2 = (x+y+z)*(x*y+y*z+z*x) + 3*(x*y*z) := by
  simp [rowTotal, rowState, Fin.sum_univ_succ]
  ring
end A264946Proof
