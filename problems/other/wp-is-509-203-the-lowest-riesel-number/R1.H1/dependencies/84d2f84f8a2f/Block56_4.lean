import Mark56_4
import Block56_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_4 : Reach 192089 1395688 249600 (scaled 192089 1395688 (atIndex mm56_4 39)) := by
  apply spin_append (i:=39) (B:=1280) reach56_3
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach56_4
