import Mark66_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment66_11 : SpinChain 196597 2178109 896 mm66_11 8 := by
  iterate 8 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment66_11
