def mergeRem (P A B : ℕ) : ℕ := ((A % P)*(B % P)) % P

def w49 : ℕ := mergeRem (blockProd 49153 13) (blockProd 1 15) (blockProd 32769 14)
def w57 : ℕ :=
  let P := blockProd 57345 13
  mergeRem P (mergeRem P (blockProd 1 15) (blockProd 32769 14)) (blockProd 49153 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : fastSweep 32769 14 (blockProd 1 15) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c49 : fastSweep 49153 13 w49 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c57 : fastSweep 57345 13 w57 = true := by decide +kernel
#print axioms c32
#print axioms c49
#print axioms c57
