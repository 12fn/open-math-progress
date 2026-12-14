set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem run_test : chunks 7 1000 100 = true := by decide +kernel
#print axioms run_test
