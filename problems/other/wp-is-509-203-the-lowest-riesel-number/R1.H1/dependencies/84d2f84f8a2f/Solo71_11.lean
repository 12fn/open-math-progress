import Mark71_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment71_11 : SpinChain 342673 2639439 768 mm71_11 65 := by
  iterate 65 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment71_11
