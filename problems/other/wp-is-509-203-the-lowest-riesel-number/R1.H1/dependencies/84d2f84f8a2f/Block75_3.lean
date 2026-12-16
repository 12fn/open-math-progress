import Solo75_3
import Block75_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_3 : Reach 485767 3609357 198656 (scaled 485767 3609357 (atIndex mm75_3 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_2
  · exact segment75_3
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_3
