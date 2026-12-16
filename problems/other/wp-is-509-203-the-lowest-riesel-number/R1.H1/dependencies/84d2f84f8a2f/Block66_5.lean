import Mark66_5
import Block66_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_5 : Reach 196597 2178109 295680 (scaled 196597 2178109 (atIndex mm66_5 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_4
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach66_5
