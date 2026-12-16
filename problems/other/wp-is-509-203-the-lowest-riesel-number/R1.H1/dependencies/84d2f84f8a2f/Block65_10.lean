import Mark65_10
import Block65_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_10 : Reach 467917 1993429 502784 (scaled 467917 1993429 (atIndex mm65_10 11)) := by
  apply spin_append (i:=11) (B:=1024) reach65_9
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach65_10
