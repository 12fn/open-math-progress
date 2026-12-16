import Mark65_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_0 : Reach 467917 1993429 49152 (scaled 467917 1993429 (atIndex mm65_0 48)) := by
  apply spin_append (y:=atIndex mm65_0 0) (i:=48) (B:=1024) reach_start
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach65_0
