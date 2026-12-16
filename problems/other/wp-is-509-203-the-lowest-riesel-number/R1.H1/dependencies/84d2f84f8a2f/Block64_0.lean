import Mark64_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_0 : Reach 345067 1876573 49152 (scaled 345067 1876573 (atIndex mm64_0 48)) := by
  apply spin_append (y:=atIndex mm64_0 0) (i:=48) (B:=1024) reach_start
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach64_0
