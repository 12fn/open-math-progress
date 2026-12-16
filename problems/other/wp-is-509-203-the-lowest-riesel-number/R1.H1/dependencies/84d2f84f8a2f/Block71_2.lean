import Mark71_2
import Block71_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_2 : Reach 342673 2639439 149760 (scaled 342673 2639439 (atIndex mm71_2 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_1
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach71_2
