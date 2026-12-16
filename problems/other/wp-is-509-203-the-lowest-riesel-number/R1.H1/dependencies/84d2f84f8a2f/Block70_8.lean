import Mark70_8
import Block70_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_8 : Reach 26773 2465343 449280 (scaled 26773 2465343 (atIndex mm70_8 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_7
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach70_8
