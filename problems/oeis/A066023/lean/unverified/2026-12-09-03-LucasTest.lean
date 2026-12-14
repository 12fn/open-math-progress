import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
example : (5 : ZMod 1266889762657)^1266889762656 = 1 := by reduce_mod_char
example : (5 : ZMod 1266889762657)^(1266889762656/2) ≠ 1 := by reduce_mod_char
