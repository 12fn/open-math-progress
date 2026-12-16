import Power5
namespace RieselBatch

theorem spin_power_step {k n B l i} (h : SpinChain k n B l i)
    (e : 3 ≤ k ∧ spinPow k n (atIndex l i) B = atIndex l (i+1)) :
    SpinChain k n B l (i+1) := by
  rw [spinPow_eq] at e
  exact spin_step h e

theorem window_power {k n B w g i}
    (e : 3 ≤ k ∧ spinPow k n (gridAt g (min w i)) ((min w (i+1) - min w i)*B) =
      gridAt g (min w (i+1))) : Window k n B w g 0 i := by
  rw [spinPow_eq] at e
  exact window_base e

end RieselBatch
#print axioms RieselBatch.spin_power_step
#print axioms RieselBatch.window_power
