import Mark57_2
import Block57_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_2 : Reach 149797 1414137 149760 (scaled 149797 1414137 (atIndex mm57_2 39)) := by
  apply spin_append (i:=39) (B:=1280) reach57_1
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach57_2
