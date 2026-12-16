import Mark58_17
import Block58_16
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_17 : Reach 325627 1472117 392960 (scaled 325627 1472117 (atIndex mm58_17 8)) := by
  apply spin_append (i:=8) (B:=1280) reach58_16
  · iterate 8 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach58_17
