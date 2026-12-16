import Mark75_0
import Power5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem powerExample : SpinChain 485767 3609357 512 mm75_0 5 := by
  iterate 5 apply spin_step
  exact spin_first
  all_goals rw [← spinPow_eq]
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.powerExample
