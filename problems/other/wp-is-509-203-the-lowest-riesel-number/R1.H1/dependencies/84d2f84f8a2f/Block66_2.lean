import Mark66_2
import Block66_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_2 : Reach 196597 2178109 147840 (scaled 196597 2178109 (atIndex mm66_2 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_1
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach66_2
