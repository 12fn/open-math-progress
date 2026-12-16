import Solo75_10
import Block75_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_10 : Reach 485767 3609357 546304 (scaled 485767 3609357 (atIndex mm75_10 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_9
  · exact segment75_10
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_10
