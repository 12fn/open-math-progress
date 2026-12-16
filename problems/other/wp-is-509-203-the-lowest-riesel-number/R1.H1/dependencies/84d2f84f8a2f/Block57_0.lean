import Mark57_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_0 : Reach 149797 1414137 49920 (scaled 149797 1414137 (atIndex mm57_0 39)) := by
  apply spin_append (y:=atIndex mm57_0 0) (i:=39) (B:=1280) reach_start
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach57_0
