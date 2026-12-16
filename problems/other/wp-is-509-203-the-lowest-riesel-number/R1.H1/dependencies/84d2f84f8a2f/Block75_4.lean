import Solo75_4
import Block75_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_4 : Reach 485767 3609357 248320 (scaled 485767 3609357 (atIndex mm75_4 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_3
  · exact segment75_4
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_4
