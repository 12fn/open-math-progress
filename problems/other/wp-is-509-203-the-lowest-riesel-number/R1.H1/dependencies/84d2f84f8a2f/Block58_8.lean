import Mark58_8
import Block58_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_8 : Reach 325627 1472117 270080 (scaled 325627 1472117 (atIndex mm58_8 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_7
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach58_8
