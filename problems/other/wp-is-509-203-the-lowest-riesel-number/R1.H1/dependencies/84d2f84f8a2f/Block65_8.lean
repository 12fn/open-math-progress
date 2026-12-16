import Mark65_8
import Block65_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_8 : Reach 467917 1993429 442368 (scaled 467917 1993429 (atIndex mm65_8 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_7
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach65_8
