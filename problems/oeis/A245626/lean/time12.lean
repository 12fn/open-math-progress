import certificate
open OMA.DecimalRace
set_option maxRecDepth 100000
example : computed 4097 4 12 1 = 198 ∧ computed 4097 4 12 (-1) = 185 := by decide +kernel
