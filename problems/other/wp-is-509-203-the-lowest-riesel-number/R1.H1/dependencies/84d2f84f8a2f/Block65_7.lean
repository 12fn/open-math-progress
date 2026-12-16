import Mark65_7
import Block65_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_7 : Reach 467917 1993429 393216 (scaled 467917 1993429 (atIndex mm65_7 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_6
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach65_7
