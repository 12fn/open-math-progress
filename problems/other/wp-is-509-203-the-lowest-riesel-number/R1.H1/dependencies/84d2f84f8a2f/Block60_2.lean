import Mark60_2
import Block60_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_2 : Reach 110413 1591999 149760 (scaled 110413 1591999 (atIndex mm60_2 39)) := by
  apply spin_append (i:=39) (B:=1280) reach60_1
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach60_2
