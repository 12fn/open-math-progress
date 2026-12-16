import Mark67_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment67_11 : SpinChain 114487 2198389 896 mm67_11 13 := by
  iterate 13 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment67_11
