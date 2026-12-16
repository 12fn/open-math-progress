import Mark75_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_0 : Reach 485767 3609357 49664 (scaled 485767 3609357 (atIndex mm75_0 97)) := by
  apply spin_append (y:=atIndex mm75_0 0) (i:=97) (B:=512) reach_start
  · iterate 97 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach75_0
