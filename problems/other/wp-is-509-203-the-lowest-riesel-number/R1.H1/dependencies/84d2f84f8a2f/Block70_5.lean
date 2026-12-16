import Mark70_5
import Block70_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_5 : Reach 26773 2465343 299520 (scaled 26773 2465343 (atIndex mm70_5 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_4
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach70_5
