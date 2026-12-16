import Mark70_12
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment70_12 : SpinChain 26773 2465343 768 mm70_12 29 := by
  iterate 29 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment70_12
