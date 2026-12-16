import FastLedger
open OpenMath.A299896.BarHistogram
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked : ledger 127 = ledgerRows[127]! := by
  rw [← fastLedger_eq]
  decide +kernel
#print axioms checked
