import Mathlib
def bitsAux : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 <<< ((n+1)^2) ||| bitsAux n
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
example : (bitsAux 1000).testBit 1000000 = true := by decide +kernel
