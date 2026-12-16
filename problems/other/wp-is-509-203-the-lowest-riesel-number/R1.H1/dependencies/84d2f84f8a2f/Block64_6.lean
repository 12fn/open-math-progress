import Mark64_6
import Block64_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_6 : Reach 345067 1876573 344064 (scaled 345067 1876573 (atIndex mm64_6 48)) := by
  apply spin_append (i:=48) (B:=1024) reach64_5
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach64_6
