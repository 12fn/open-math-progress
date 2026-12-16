import Mark74_14
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_14 : SpinChain 428639 3506452 512 mm74_14 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment74_14
