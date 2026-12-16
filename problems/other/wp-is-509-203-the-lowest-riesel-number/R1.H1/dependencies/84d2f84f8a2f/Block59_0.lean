import Mark59_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_0 : Reach 234847 1535589 49920 (scaled 234847 1535589 (atIndex mm59_0 39)) := by
  apply spin_append (y:=atIndex mm59_0 0) (i:=39) (B:=1280) reach_start
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach59_0
