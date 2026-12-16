import SparseLedger
open OpenMath.A299896.BarHistogram
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem test : sparseLedger 0 = ledgerRows[0]! := by decide +kernel
#print axioms test
