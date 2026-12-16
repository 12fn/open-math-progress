import Density
open OMA.DecimalMultinomial
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
example : checkDensity 12 54 = true := by decide +kernel
