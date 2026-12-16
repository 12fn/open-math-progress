import Solo75_12
import Block75_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_12 : Reach 485767 3609357 645632 (scaled 485767 3609357 (atIndex mm75_12 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_11
  · exact segment75_12
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_12
