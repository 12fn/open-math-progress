import Mark67_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_0 : Reach 114487 2198389 49280 (scaled 114487 2198389 (atIndex mm67_0 55)) := by
  apply spin_append (y:=atIndex mm67_0 0) (i:=55) (B:=896) reach_start
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach67_0
