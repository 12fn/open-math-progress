import Mark71_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_0 : Reach 342673 2639439 49920 (scaled 342673 2639439 (atIndex mm71_0 65)) := by
  apply spin_append (y:=atIndex mm71_0 0) (i:=65) (B:=768) reach_start
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach71_0
