import Mark58_3
import Block58_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_3 : Reach 325627 1472117 199680 (scaled 325627 1472117 (atIndex mm58_3 39)) := by
  apply spin_append (i:=39) (B:=1280) reach58_2
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach58_3
