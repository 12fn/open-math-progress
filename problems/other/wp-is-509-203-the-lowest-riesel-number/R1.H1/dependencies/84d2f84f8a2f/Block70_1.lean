import Mark70_1
import Block70_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_1 : Reach 26773 2465343 99840 (scaled 26773 2465343 (atIndex mm70_1 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_0
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach70_1
