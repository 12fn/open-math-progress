import PowerStep5
import Mark77_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_0 : Reach 415267 3771929 49664 (scaled 415267 3771929 (atIndex mm77_0 97)) := by
  apply spin_append (y:=atIndex mm77_0 0) (i:=97) (B:=512) reach_start
  · iterate 97 apply spin_power_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach77_0
