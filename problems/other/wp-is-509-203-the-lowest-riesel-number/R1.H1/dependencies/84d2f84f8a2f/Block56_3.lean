import Mark56_3
import Block56_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_3 : Reach 192089 1395688 199680 (scaled 192089 1395688 (atIndex mm56_3 39)) := by
  apply spin_append (i:=39) (B:=1280) reach56_2
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach56_3
