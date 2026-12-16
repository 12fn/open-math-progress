import PowerStep5
import Mark78_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment78_4 : SpinChain 123547 3804809 512 mm78_4 97 := by
  iterate 97 apply spin_power_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment78_4
