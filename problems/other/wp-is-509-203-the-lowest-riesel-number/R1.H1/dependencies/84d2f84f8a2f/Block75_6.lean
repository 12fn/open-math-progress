import Solo75_6
import Block75_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_6 : Reach 485767 3609357 347648 (scaled 485767 3609357 (atIndex mm75_6 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_5
  · exact segment75_6
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_6
