import Mark58_2
import Block58_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_2 : Reach 325627 1472117 149760 (scaled 325627 1472117 (atIndex mm58_2 39)) := by
  apply spin_append (i:=39) (B:=1280) reach58_1
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach58_2
