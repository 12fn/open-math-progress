import GridReach
import JoinTest
namespace RieselBatch
set_option maxHeartbeats 0 in
def gt0 := eval% gridPoints 14347 25997 4 1024 startTest
set_option maxHeartbeats 0 in
theorem grid_test0 : GridReach 14347 25997 4 0 1024 gt0 := by
  apply window_start 10 (by decide)
  iterate 10 all_goals apply window_pair
  all_goals apply window_base
  all_goals decide +kernel

set_option maxHeartbeats 0 in
def gt1 := eval% gridPoints 14347 25997 4 476 (gridAt gt0 1024)
set_option maxHeartbeats 0 in
theorem grid_test1 : GridReach 14347 25997 4 4096 476 gt1 := by
  apply window_push 9 grid_test0 (by decide +kernel)
  iterate 9 all_goals apply window_pair
  all_goals apply window_base
  all_goals decide +kernel

theorem grid_test_zero : Reach 14347 25997 6000 0 := by
  rw [← show scaled 14347 25997 (gridAt gt1 476) = 0 by decide +kernel]
  exact grid_test1
end RieselBatch
#print axioms RieselBatch.grid_test0
#print axioms RieselBatch.grid_test1
#print axioms RieselBatch.grid_test_zero
