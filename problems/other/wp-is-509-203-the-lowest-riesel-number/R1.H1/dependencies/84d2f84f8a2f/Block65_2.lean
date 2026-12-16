import Mark65_2
import Block65_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_2 : Reach 467917 1993429 147456 (scaled 467917 1993429 (atIndex mm65_2 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_1
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach65_2
