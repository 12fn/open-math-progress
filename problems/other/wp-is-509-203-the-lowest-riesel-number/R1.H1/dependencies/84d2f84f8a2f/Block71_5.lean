import Mark71_5
import Block71_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_5 : Reach 342673 2639439 299520 (scaled 342673 2639439 (atIndex mm71_5 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_4
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach71_5
