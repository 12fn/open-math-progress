import Mark58_6
import Block58_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_6 : Reach 325627 1472117 241920 (scaled 325627 1472117 (atIndex mm58_6 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_5
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach58_6
