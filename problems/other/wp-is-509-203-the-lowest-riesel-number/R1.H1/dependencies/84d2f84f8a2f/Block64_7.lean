import Mark64_7
import Block64_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_7 : Reach 345067 1876573 393216 (scaled 345067 1876573 (atIndex mm64_7 48)) := by
  apply spin_append (i:=48) (B:=1024) reach64_6
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach64_7
