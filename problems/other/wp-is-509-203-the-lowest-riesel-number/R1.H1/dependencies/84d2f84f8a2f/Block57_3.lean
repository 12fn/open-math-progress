import Mark57_3
import Block57_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_3 : Reach 149797 1414137 199680 (scaled 149797 1414137 (atIndex mm57_3 39)) := by
  apply spin_append (i:=39) (B:=1280) reach57_2
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach57_3
