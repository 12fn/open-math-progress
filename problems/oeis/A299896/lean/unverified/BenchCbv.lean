import Prefix
open OpenMath.A299896.BarHistogram
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check0 : ledger 0 = ledgerRows[0]! := by decide_cbv
#print axioms check0
