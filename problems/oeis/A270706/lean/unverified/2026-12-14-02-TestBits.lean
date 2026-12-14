import Mathlib
example : (1:ℕ) <<< 65536 >>> 65536 = 1 := by decide +kernel
example : ((1:ℕ) <<< 4194304 ||| (1:ℕ) <<< 12) >>> 4194304 = 1 := by decide +kernel
example : ((1:ℕ) <<< 16777216 ||| (1:ℕ) <<< 12) >>> 16777216 = 1 := by decide +kernel
