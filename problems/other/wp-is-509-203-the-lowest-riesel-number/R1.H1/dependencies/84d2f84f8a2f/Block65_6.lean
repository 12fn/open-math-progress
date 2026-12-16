import Mark65_6
import Block65_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_6 : Reach 467917 1993429 344064 (scaled 467917 1993429 (atIndex mm65_6 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_5
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach65_6
