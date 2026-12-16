import PowerStep5
import Mark77_12
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment77_12 : SpinChain 415267 3771929 512 mm77_12 97 := by
  iterate 97 apply spin_power_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.segment77_12
