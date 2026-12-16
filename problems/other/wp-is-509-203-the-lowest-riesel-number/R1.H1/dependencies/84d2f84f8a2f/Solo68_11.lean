import Mark68_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment68_11 : SpinChain 450457 2307905 896 mm68_11 44 := by
  iterate 44 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment68_11
