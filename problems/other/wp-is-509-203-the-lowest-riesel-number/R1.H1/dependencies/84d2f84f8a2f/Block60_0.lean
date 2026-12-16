import Mark60_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_0 : Reach 110413 1591999 49920 (scaled 110413 1591999 (atIndex mm60_0 39)) := by
  apply spin_append (y:=atIndex mm60_0 0) (i:=39) (B:=1280) reach_start
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach60_0
