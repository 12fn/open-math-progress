import Verify
open Annuli
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
theorem L10a63_1 : obstruction [[-1, -1, 1, 1, 1, 1, 0], [0, -1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 1, 1, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 1, 0, 1, 0], [0, 0, 0, -1, -1, -1, -1]] 5 0 = true := by decide +kernel
#print axioms L10a63_1
