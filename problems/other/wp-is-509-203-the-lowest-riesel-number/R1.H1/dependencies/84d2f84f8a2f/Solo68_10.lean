import Mark68_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment68_10 : SpinChain 450457 2307905 896 mm68_10 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment68_10
