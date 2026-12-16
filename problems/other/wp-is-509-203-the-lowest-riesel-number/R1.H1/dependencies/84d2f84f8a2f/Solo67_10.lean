import Mark67_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment67_10 : SpinChain 114487 2198389 896 mm67_10 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment67_10
