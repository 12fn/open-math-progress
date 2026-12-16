import Mark64_8
import Block64_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_8 : Reach 345067 1876573 442368 (scaled 345067 1876573 (atIndex mm64_8 48)) := by
  apply spin_append (i:=48) (B:=1024) reach64_7
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach64_8
