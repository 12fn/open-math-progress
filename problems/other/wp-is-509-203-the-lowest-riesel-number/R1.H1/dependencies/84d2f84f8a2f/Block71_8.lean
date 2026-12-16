import Mark71_8
import Block71_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_8 : Reach 342673 2639439 449280 (scaled 342673 2639439 (atIndex mm71_8 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_7
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach71_8
