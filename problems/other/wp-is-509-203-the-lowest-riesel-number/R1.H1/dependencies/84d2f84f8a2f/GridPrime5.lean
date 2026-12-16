import GridSeed5
namespace RieselBatch
set_option maxHeartbeats 0 in
def gExampleA := eval% gridPoints 267763 264115 64 1024 gridSeedExample
set_option maxHeartbeats 0 in
theorem gridLargeA : GridReach 267763 264115 64 0 1024 gExampleA := by
  apply window_start 10 (by decide)
  iterate 10 all_goals apply window_pair
  all_goals apply window_base
  all_goals decide +kernel

set_option maxHeartbeats 0 in
def gExampleB := eval% gridPoints 267763 264115 64 85 (gridAt gExampleA 1024)
set_option maxHeartbeats 0 in
theorem gridLargeB : GridReach 267763 264115 64 65536 85 gExampleB := by
  apply window_push 7 gridLargeA (by decide +kernel)
  iterate 7 all_goals apply window_pair
  all_goals apply window_base
  all_goals decide +kernel

set_option maxHeartbeats 0 in
theorem gridPrimeExample : Success 267763 := by
  apply quarter_end 267763 264115 81 _ _ gridLargeB
  decide +kernel
end RieselBatch
#print axioms RieselBatch.gridLargeA
#print axioms RieselBatch.gridLargeB
#print axioms RieselBatch.gridPrimeExample
