import Mark66_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment66_10 : SpinChain 196597 2178109 896 mm66_10 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment66_10
