import Work
open OMA.DecimalMultinomial
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
example : checkSum 44 = true := by decide +kernel
