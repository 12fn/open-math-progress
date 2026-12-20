import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Lift

abbrev K := Fin 13
abbrev D := Fin 3
abbrev J := Fin 4
abbrev I := Fin 10
def s (b : Bool) : ℤ := if b then -1 else 1
theorem sx (a b : Bool) : s (a ^^ b) = s a * s b := by cases a <;> cases b <;> decide
theorem sq (a : Bool) : s a * s a = 1 := by cases a <;> decide

def Orth {U V : Type} [Fintype V] (f : U → V → Bool) :=
  ∀ a c, a ≠ c → ∑ i, s (f a i) * s (f c i) = 0

def OK (n : ℕ) := ∃ f : K → Fin n → Bool, Orth f

def acc : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + acc n (fun i => f i.succ)

theorem acc_eq (n : ℕ) (f : Fin n → ℤ) : acc n f = ∑ i, f i := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [Fin.sum_univ_succ, acc, ih]

def direction (d : D) (i : J) : Bool :=
  (if d.val = 0 then 12 else if d.val = 1 then 10 else 6 : ℕ).testBit i.val
theorem dirBal (d : D) : ∑ j, s (direction d j) = 0 := by
  rw [← acc_eq]
  revert d
  decide +kernel
theorem dirOrth : Orth direction := by
  unfold Orth
  simp_rw [← acc_eq]
  decide +kernel
end Lift
