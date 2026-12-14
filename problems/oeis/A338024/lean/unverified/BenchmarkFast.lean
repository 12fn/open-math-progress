import FastDefs
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
example : ∀ i : Fin 64, BaseCert.secondaryGood ⟨2048+i.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
example : ∀ i : Fin 16, BaseCert.primaryGood ⟨128+i.val, by omega⟩ := by decide +kernel
