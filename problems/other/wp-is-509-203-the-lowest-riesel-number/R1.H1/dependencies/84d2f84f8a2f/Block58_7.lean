import Mark58_7
import Block58_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_7 : Reach 325627 1472117 256000 (scaled 325627 1472117 (atIndex mm58_7 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_6
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach58_7
