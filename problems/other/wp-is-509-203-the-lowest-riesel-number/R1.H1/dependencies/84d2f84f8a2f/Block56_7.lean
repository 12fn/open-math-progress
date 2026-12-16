import Mark56_7
import Block56_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_7 : Reach 192089 1395688 372480 (scaled 192089 1395688 (atIndex mm56_7 18)) := by
  apply spin_append (i:=18) (B:=1280) reach56_6
  · iterate 18 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach56_7
