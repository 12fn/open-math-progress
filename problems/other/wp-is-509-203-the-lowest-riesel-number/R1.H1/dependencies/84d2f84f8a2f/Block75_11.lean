import Solo75_11
import Block75_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_11 : Reach 485767 3609357 595968 (scaled 485767 3609357 (atIndex mm75_11 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_10
  · exact segment75_11
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_11
