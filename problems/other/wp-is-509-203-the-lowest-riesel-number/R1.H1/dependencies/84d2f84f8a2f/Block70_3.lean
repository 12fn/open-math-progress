import Mark70_3
import Block70_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_3 : Reach 26773 2465343 199680 (scaled 26773 2465343 (atIndex mm70_3 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_2
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach70_3
