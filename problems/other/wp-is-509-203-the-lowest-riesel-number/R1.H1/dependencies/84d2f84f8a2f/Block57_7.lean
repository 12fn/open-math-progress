import Mark57_7
import Block57_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_7 : Reach 149797 1414137 377600 (scaled 149797 1414137 (atIndex mm57_7 22)) := by
  apply spin_append (i:=22) (B:=1280) reach57_6
  · iterate 22 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach57_7
