import Solo75_9
import Block75_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_9 : Reach 485767 3609357 496640 (scaled 485767 3609357 (atIndex mm75_9 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_8
  · exact segment75_9
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_9
