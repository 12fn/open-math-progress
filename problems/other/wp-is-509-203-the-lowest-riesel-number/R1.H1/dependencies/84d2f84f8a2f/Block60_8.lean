import Mark60_8
import Block60_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_8 : Reach 110413 1591999 424960 (scaled 110413 1591999 (atIndex mm60_8 20)) := by
  apply spin_append (i:=20) (B:=1280) reach60_7
  · iterate 20 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach60_8
