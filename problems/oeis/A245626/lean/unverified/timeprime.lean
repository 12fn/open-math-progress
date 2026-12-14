import certificate
open OMA.DecimalRace
set_option maxRecDepth 100000
example : (primeMask (2^20+1)).testBit 1048573 = true := by decide +kernel
