import Mark64_9
import Block64_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_9 : Reach 345067 1876573 474112 (scaled 345067 1876573 (atIndex mm64_9 31)) := by
  apply spin_append (i:=31) (B:=1024) reach64_8
  · iterate 31 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach64_9
