import Mark72_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_9 : SpinChain 113983 3201175 640 mm72_9 78 := by
  iterate 78 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment72_9
