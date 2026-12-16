import PowerStep5
import Mark78_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach78_0 : Reach 123547 3804809 49664 (scaled 123547 3804809 (atIndex mm78_0 97)) := by
  apply spin_append (y:=atIndex mm78_0 0) (i:=97) (B:=512) reach_start
  · iterate 97 apply spin_power_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach78_0
