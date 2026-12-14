
def extraW0 : ℕ :=
  let P := blockProd 65537 12
  (mergeRem P (mergeRem P (mergeRem P (blockProd 1 15) (blockProd 32769 14)) (blockProd 49153 13)) (blockProd 57345 13))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extraC0 : fastSweep 65537 12 extraW0 = true := by decide +kernel
