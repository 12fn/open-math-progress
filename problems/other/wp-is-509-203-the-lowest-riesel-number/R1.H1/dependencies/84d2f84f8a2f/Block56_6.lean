import Mark56_6
import Block56_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_6 : Reach 192089 1395688 349440 (scaled 192089 1395688 (atIndex mm56_6 39)) := by
  apply spin_append (i:=39) (B:=1280) reach56_5
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach56_6
