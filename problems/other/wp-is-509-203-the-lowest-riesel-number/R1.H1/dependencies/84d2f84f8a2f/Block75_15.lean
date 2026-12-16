import Solo75_15
import Block75_14
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_15 : Reach 485767 3609357 794624 (scaled 485767 3609357 (atIndex mm75_15 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_14
  · exact segment75_15
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_15
