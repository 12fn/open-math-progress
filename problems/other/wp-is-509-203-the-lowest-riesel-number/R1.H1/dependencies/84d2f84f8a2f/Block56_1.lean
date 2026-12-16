import Mark56_1
import Block56_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_1 : Reach 192089 1395688 99840 (scaled 192089 1395688 (atIndex mm56_1 39)) := by
  apply spin_append (i:=39) (B:=1280) reach56_0
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach56_1
