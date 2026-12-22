import Verify
open Annuli
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
theorem L9a30_1 : obstruction [[-2, 0, 0], [0, 1, 0], [1, -1, 2]] 3 0 = true := by decide +kernel
#print axioms L9a30_1
