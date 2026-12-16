import Mark66_1
import Block66_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_1 : Reach 196597 2178109 98560 (scaled 196597 2178109 (atIndex mm66_1 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_0
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach66_1
