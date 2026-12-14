import Mathlib
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
example : ∀ i : Fin 121, 6561^3 < (531442+i.val)^2 ∧ (531442+i.val)^2 ≤ 6562^3 ∧
  6562^3-(531442+i.val)^2 ≠ (Nat.sqrt ((531442+i.val)^3-1)+1)^2-(531442+i.val)^3 := by
  decide +kernel
