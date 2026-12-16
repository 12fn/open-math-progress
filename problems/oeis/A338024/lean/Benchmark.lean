import BaseData
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
example : ∀ i : Fin 1024, BaseCert.good ⟨153600+i.val, by omega⟩ := by decide +kernel
