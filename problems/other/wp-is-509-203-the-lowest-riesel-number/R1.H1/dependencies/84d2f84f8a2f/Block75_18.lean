import Solo75_18
import Block75_17
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_18 : Reach 485767 3609357 903680 (scaled 485767 3609357 (atIndex mm75_18 19)) := by
  apply spin_append (i:=19) (B:=512) reach75_17
  · exact segment75_18
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_18
