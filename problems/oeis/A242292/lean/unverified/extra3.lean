
def extraW3 : ℕ :=
  let P := blockProd 77825 12
  (mergeRem P (mergeRem P (mergeRem P (mergeRem P (mergeRem P (mergeRem P (blockProd 1 15) (blockProd 32769 14)) (blockProd 49153 13)) (blockProd 57345 13)) (blockProd 65537 12)) (blockProd 69633 12)) (blockProd 73729 12))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extraC3 : fastSweep 77825 12 extraW3 = true := by decide +kernel
