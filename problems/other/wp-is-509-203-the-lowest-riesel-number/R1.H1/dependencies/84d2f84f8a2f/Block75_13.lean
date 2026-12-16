import Solo75_13
import Block75_12
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_13 : Reach 485767 3609357 695296 (scaled 485767 3609357 (atIndex mm75_13 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_12
  · exact segment75_13
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_13
