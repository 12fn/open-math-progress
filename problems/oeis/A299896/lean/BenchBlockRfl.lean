import Prefix
open OpenMath.A299896.BarHistogram
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def four (b : Fin 32) (i : Fin 4) : Fin 128 := ⟨4 * b.val + i.val, by omega⟩
private def block (b : Fin 32) : Prop := ∀ i : Fin 4, ledger (four b i) = ledgerRows[(four b i).val]!
theorem check0 : block 0 := by
  intro i
  fin_cases i <;> rfl
#print axioms check0
