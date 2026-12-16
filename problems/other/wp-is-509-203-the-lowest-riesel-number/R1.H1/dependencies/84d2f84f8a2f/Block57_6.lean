import Mark57_6
import Block57_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_6 : Reach 149797 1414137 349440 (scaled 149797 1414137 (atIndex mm57_6 39)) := by
  apply spin_append (i:=39) (B:=1280) reach57_5
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach57_6
