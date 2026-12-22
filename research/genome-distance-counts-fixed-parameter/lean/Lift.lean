import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring

open Finset
namespace IntegerLift

def scale (j : ℕ) := 2^j * j.factorial

theorem shift (j i : ℕ) :
    scale (j+(i+1)) = 2*(i+1) * scale j *
      (2^i * (j+(i+1)).choose (i+1) * i.factorial) := by
  unfold scale
  rw [← Nat.add_choose_mul_factorial_mul_factorial j (i+1), Nat.factorial_succ i,
      pow_add, pow_succ]
  ring

theorem convolution (j i : ℕ) :
    scale (j+i) = (j+i).choose i * scale j * scale i := by
  unfold scale
  rw [← Nat.add_choose_mul_factorial_mul_factorial j i, pow_add]
  ring

section
variable {V : Type*} [AddCommGroup V]
variable (op : ℕ → V →+ V) (rhs : ℕ → V) (adj : V → V)

/-- The matrices indexed by the amount of increase in total T,Z degree. -/
def satisfies (x : ℕ → V) (n : ℕ) : Prop :=
  ∑ i ∈ range (n+1), op i (x (n-i)) = rhs n

def numerator (x : ℕ → V) (n : ℕ) : V :=
  adj (rhs n - ∑ i ∈ range n, op (i+1) (x (n-(i+1))))

variable {op rhs adj} {det : ℤ}

theorem exact_step (adjoint : ∀ v, adj (op 0 v) = det • v)
    {x y : ℕ → V} {n : ℕ} (true_eq : satisfies op rhs x n)
    (prev : ∀ m < n, y m = x m) :
    numerator op rhs adj y n = det • x n := by
  unfold numerator
  have lower :
      ∑ i ∈ range n, op (i+1) (y (n-(i+1))) =
      ∑ i ∈ range n, op (i+1) (x (n-(i+1))) := by
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [prev _ (by omega)]
  unfold satisfies at true_eq
  rw [sum_range_succ',Nat.sub_zero] at true_eq
  rw [lower, ← true_eq, add_sub_cancel_left, adjoint]

/-- A division routine only has to invert the determinant on its image.
The numerator at every computed layer is in that image. -/
theorem recover (adjoint : ∀ v, adj (op 0 v) = det • v)
    (divide : V → V) (div_ok : ∀ v, divide (det • v) = v)
    (x y : ℕ → V) (bound : ℕ)
    (true_eq : ∀ n ≤ bound, satisfies op rhs x n)
    (steps : ∀ n ≤ bound, y n = divide (numerator op rhs adj y n)) :
    ∀ n ≤ bound, numerator op rhs adj y n = det • x n ∧ y n = x n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have h := exact_step adjoint (true_eq n hn)
      (y := y) (fun m hm => (ih m hm (le_trans hm.le hn)).2)
    exact ⟨h,by rw [steps n hn,h,div_ok]⟩
end
#print axioms shift
#print axioms convolution
#print axioms recover
end IntegerLift
