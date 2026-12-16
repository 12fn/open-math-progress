import Solo75_7
import Block75_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_7 : Reach 485767 3609357 397312 (scaled 485767 3609357 (atIndex mm75_7 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_6
  · exact segment75_7
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_7
