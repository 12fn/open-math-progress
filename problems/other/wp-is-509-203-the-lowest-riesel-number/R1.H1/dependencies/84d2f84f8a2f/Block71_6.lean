import Mark71_6
import Block71_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_6 : Reach 342673 2639439 349440 (scaled 342673 2639439 (atIndex mm71_6 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_5
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach71_6
