import Solo75_8
import Block75_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_8 : Reach 485767 3609357 446976 (scaled 485767 3609357 (atIndex mm75_8 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_7
  · exact segment75_8
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_8
