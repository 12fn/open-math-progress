import SparseAllLedger
open OpenMath.A299896.BarHistogram
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem test : sparseLedger 127 = ledgerRows[127]! := by decide +kernel
#print axioms test
