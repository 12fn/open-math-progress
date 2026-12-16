import Mark58_1
import Block58_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_1 : Reach 325627 1472117 99840 (scaled 325627 1472117 (atIndex mm58_1 39)) := by
  apply spin_append (i:=39) (B:=1280) reach58_0
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach58_1
