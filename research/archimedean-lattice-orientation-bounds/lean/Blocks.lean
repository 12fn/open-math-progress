import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic

namespace Strip

def step {ι : Type} [Fintype ι] (m : ι → ι → ℕ) (x : ι → ℕ) (i : ι) :=
  ∑ j, m i j * x j

def run {ι : Type} [Fintype ι] (m : ι → ι → ℕ) (x : ι → ℕ) : ℕ → ι → ℕ
  | 0 => x
  | k+1 => step m (run m x k)

variable {ι : Type} [Fintype ι] (m : ι → ι → ℕ)
theorem propagate {x y : ι → ℕ} {a b : ℕ} (h : ∀ i, a*x i ≤ b*y i) (i : ι) :
    a * step m x i ≤ b * step m y i := by
  unfold step
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Nat.mul_left_comm a, Nat.mul_left_comm b]
  exact Nat.mul_le_mul_left _ (h j)

theorem upper (v : ι → ℕ) (a b : ℕ) (h : ∀ i, a*step m v i ≤ b*v i)
    (k : ℕ) (i : ι) : a^k * run m v k i ≤ b^k * v i := by
  induction k generalizing i with
  | zero => simp [run]
  | succ k ih =>
    rw [pow_succ', pow_succ', run, Nat.mul_assoc, Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left a (propagate m ih i))
    rw [Nat.mul_left_comm a, Nat.mul_left_comm b]
    exact Nat.mul_le_mul_left _ (h i)

theorem lower (v : ι → ℕ) (a b : ℕ) (h : ∀ i, b*v i ≤ a*step m v i)
    (k : ℕ) (i : ι) : b^k * v i ≤ a^k * run m v k i := by
  induction k generalizing i with
  | zero => simp [run]
  | succ k ih =>
    rw [pow_succ', pow_succ', run, Nat.mul_assoc, Nat.mul_assoc]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left a (propagate m ih i))
    rw [Nat.mul_left_comm b, Nat.mul_left_comm a]
    exact Nat.mul_le_mul_left _ (h i)

def chains : List Nat → Bool → Nat
  | [], _ => 1
  | k::ks, prev => ((List.range k).map (fun x =>
      if prev && x == 0 then 0 else chains ks (x == 0))).sum

def binary (d : Nat) : Nat :=
  ((List.range (2^d)).filter (fun x => x != 0 && x+1 != 2^d)).length

theorem small :
    chains [3,5,3,5,3] false = 536 ∧
    9 * 3^3 * 5^2 + 2 * chains [3,5,3,5,3] false = 7147 ∧
    7147 < 3^2 * 805 ∧
    binary 3 = 6 ∧ binary 4 = 14 ∧
    (binary 3)^6 - 1 < 6^6 ∧
    (binary 4)^4 - 1 < 14^4 ∧
    14^3 < 2^6 * 7^2 := by decide +kernel

#print axioms upper
#print axioms lower
#print axioms small
end Strip
