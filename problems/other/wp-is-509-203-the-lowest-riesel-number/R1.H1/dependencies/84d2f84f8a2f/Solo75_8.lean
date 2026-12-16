import Mark75_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment75_8 : SpinChain 485767 3609357 512 mm75_8 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment75_8
