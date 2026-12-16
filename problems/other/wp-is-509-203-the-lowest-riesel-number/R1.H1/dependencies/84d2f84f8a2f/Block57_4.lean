import Mark57_4
import Block57_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_4 : Reach 149797 1414137 249600 (scaled 149797 1414137 (atIndex mm57_4 39)) := by
  apply spin_append (i:=39) (B:=1280) reach57_3
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach57_4
