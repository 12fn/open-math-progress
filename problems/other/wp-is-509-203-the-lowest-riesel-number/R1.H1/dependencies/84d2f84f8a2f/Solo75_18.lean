import Mark75_18
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment75_18 : SpinChain 485767 3609357 512 mm75_18 19 := by
  iterate 19 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment75_18
