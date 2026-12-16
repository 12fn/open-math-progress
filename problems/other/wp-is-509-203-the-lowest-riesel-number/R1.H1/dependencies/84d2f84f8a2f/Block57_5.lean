import Mark57_5
import Block57_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_5 : Reach 149797 1414137 299520 (scaled 149797 1414137 (atIndex mm57_5 39)) := by
  apply spin_append (i:=39) (B:=1280) reach57_4
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach57_5
