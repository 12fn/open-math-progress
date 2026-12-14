import Mathlib
set_option maxRecDepth 2000
set_option maxHeartbeats 100000
example : (((1:ℕ) <<< 1000000) - 1) &&& ((1:ℕ) <<< 500000) = (1:ℕ) <<< 500000 := by decide +kernel
example : ((2:ℕ)^1000000 - 1) % (2^100-1) = 0 := by decide +kernel

