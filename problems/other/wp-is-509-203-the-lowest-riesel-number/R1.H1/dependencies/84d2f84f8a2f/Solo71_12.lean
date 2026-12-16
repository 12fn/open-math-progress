import Mark71_12
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment71_12 : SpinChain 342673 2639439 768 mm71_12 65 := by
  iterate 65 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment71_12
