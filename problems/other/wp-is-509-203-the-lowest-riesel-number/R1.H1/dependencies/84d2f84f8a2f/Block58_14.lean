import Mark58_14
import Block58_13
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_14 : Reach 325627 1472117 354560 (scaled 325627 1472117 (atIndex mm58_14 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_13
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach58_14
