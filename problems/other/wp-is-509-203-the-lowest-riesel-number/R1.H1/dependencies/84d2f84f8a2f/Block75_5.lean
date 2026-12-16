import Solo75_5
import Block75_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_5 : Reach 485767 3609357 297984 (scaled 485767 3609357 (atIndex mm75_5 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_4
  · exact segment75_5
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_5
