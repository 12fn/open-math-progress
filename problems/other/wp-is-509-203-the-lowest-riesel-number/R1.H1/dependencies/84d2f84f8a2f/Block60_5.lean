import Mark60_5
import Block60_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_5 : Reach 110413 1591999 299520 (scaled 110413 1591999 (atIndex mm60_5 39)) := by
  apply spin_append (i:=39) (B:=1280) reach60_4
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach60_5
