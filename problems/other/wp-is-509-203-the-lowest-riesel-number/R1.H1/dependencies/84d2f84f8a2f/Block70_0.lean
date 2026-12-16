import Mark70_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_0 : Reach 26773 2465343 49920 (scaled 26773 2465343 (atIndex mm70_0 65)) := by
  apply spin_append (y:=atIndex mm70_0 0) (i:=65) (B:=768) reach_start
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach70_0
