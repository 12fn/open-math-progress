import JoinTest
import PowerStep5
namespace RieselBatch

set_option maxHeartbeats 0 in
def gTiny_0 := eval% gridPoints 14347 25997 1200 4 startTest
set_option maxHeartbeats 0 in
theorem grTiny_0 : GridReach 14347 25997 1200 0 4 gTiny_0 := by
  apply window_start 2 (by decide)
  iterate 2 all_goals apply window_pair
  all_goals apply window_power
  all_goals decide +kernel

set_option maxHeartbeats 0 in
def gTiny_1 := eval% gridPoints 14347 25997 1200 1 (gridAt gTiny_0 4)
set_option maxHeartbeats 0 in
theorem examplePowerReach : GridReach 14347 25997 1200 4800 1 gTiny_1 := by
  apply window_push 0 grTiny_0 (by decide +kernel)
  all_goals apply window_power
  all_goals decide +kernel
end RieselBatch
namespace RieselBatch
theorem examplePowerZero : Reach 14347 25997 6000 0 := by
  rw [← show scaled 14347 25997 (gridAt gTiny_1 1) = 0 by decide +kernel]
  exact examplePowerReach
end RieselBatch
#print axioms RieselBatch.examplePowerZero
