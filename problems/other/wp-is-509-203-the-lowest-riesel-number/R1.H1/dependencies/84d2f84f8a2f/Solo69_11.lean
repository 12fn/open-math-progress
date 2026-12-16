import Mark69_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment69_11 : SpinChain 275293 2335007 896 mm69_11 52 := by
  iterate 52 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment69_11
