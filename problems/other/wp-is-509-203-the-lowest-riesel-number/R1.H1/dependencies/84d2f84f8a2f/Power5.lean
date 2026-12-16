import GridReach
namespace RieselBatch

def spinPow (k n y : ℕ) : ℕ → ℕ
  | 0 => y
  | j+1 =>
    let x := spinPow k n y j
    spun k n ((1 <<< n)-1) (((k-2) <<< n)-1) ((k <<< n)-1) (x^2)

theorem spinPow_eq (k n y j : ℕ) : spinPow k n y j = spin k n y j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [spinPow, spin, ih, sq]

end RieselBatch
#print axioms RieselBatch.spinPow_eq
