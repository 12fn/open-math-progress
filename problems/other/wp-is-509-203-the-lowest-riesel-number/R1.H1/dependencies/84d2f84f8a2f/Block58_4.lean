import Mark58_4
import Block58_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_4 : Reach 325627 1472117 213760 (scaled 325627 1472117 (atIndex mm58_4 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_3
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach58_4
