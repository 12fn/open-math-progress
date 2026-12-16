import Common
open RieselBatch
set_option maxHeartbeats 0 in
theorem extra1211 : Success 1211 := test_ok 1211 25242 3 (by decide +kernel)
#print axioms extra1211
