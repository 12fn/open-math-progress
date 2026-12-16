import Mark66_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment66_6 : SpinChain 196597 2178109 896 mm66_6 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment66_6
