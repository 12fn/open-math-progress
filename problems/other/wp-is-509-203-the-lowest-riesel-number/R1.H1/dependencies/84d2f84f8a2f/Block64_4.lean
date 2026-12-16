import Mark64_4
import Block64_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_4 : Reach 345067 1876573 245760 (scaled 345067 1876573 (atIndex mm64_4 48)) := by
  apply spin_append (i:=48) (B:=1024) reach64_3
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach64_4
