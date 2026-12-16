import Mark71_7
import Block71_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_7 : Reach 342673 2639439 399360 (scaled 342673 2639439 (atIndex mm71_7 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_6
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach71_7
