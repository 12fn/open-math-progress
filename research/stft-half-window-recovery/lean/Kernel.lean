import Data
import Mathlib.Algebra.BigOperators.Fin
namespace ST
def total : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + total n (fun i => f i.succ)

theorem total_eq {n : ℕ} (f : Fin n → ℤ) : total n f = ∑ i, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Fin.sum_univ_succ, ih]

def window (r : Fin 6) (i : Idx) : Bool :=
  decide (i.val ≤ 4*r.val ∧ 4*r.val < i.val + 8)
def lag (i j : Idx) : Fin 31 := ⟨15 + j.val - i.val, by omega⟩
def coeff (r : Fin 6) (d : Fin 31) (i j : Idx) : ℤ :=
  if window r i && window r j && lag i j == d then H i j else 0

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
theorem nonzero : ∀ i, center i ≠ 0 := by decide +kernel
theorem changed : H 1 1 ≠ 0 := by decide +kernel
theorem tr : total 16 (fun i => H i i) = 0 := by decide +kernel
theorem moment : total 16 (fun i => (i.val : ℤ) * H i i) = -527363 := by decide +kernel
theorem ds : ∀ i, 0 < D i := by decide +kernel
theorem cs : 0 < C := by decide +kernel
theorem gram : ∀ i j, C * (100000 * center i * center j + H i j -
    (if i = j then 500 else 0)) =
    total 16 (fun k => U i k * D k * U j k) := by decide +kernel
theorem kernel : ∀ r d, total 16 (fun i => total 16 (coeff r d i)) = 0 := by
  decide +kernel
end ST
#print axioms ST.moment
#print axioms ST.gram
#print axioms ST.kernel
