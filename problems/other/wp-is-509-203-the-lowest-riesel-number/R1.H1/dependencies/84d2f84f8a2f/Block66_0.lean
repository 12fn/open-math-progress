import Mark66_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_0 : Reach 196597 2178109 49280 (scaled 196597 2178109 (atIndex mm66_0 55)) := by
  apply spin_append (y:=atIndex mm66_0 0) (i:=55) (B:=896) reach_start
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach66_0
