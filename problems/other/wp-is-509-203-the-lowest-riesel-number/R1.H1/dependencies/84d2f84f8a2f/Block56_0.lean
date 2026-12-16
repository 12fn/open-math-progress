import Mark56_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_0 : Reach 192089 1395688 49920 (scaled 192089 1395688 (atIndex mm56_0 39)) := by
  apply spin_append (y:=atIndex mm56_0 0) (i:=39) (B:=1280) reach_start
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach56_0
