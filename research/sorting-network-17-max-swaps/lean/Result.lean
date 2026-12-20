import Data17

namespace Sort17

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

theorem certificate : valid sorter labels = true := by decide +kernel

theorem witnessValid : Function.Bijective witness := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem witnessScore : swaps sorter witness = 53 := by decide +kernel

theorem maximum :
    (∀ p : Fin 17 → Fin 17, Function.Bijective p → swaps sorter p ≤ 53) ∧
    (∃ p : Fin 17 → Fin 17, Function.Bijective p ∧ swaps sorter p = 53) :=
  ⟨sound certificate, witness, witnessValid, witnessScore⟩

#print axioms maximum

end Sort17
