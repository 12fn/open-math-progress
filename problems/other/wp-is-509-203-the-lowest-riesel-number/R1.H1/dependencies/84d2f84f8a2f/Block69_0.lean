import Mark69_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_0 : Reach 275293 2335007 49280 (scaled 275293 2335007 (atIndex mm69_0 55)) := by
  apply spin_append (y:=atIndex mm69_0 0) (i:=55) (B:=896) reach_start
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach69_0
