import Solo75_14
import Block75_13
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_14 : Reach 485767 3609357 744960 (scaled 485767 3609357 (atIndex mm75_14 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_13
  · exact segment75_14
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_14
