import Solo75_16
import Block75_15
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_16 : Reach 485767 3609357 844288 (scaled 485767 3609357 (atIndex mm75_16 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_15
  · exact segment75_16
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_16
