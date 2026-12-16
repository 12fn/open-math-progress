import Solo75_2
import Block75_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_2 : Reach 485767 3609357 148992 (scaled 485767 3609357 (atIndex mm75_2 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_1
  · exact segment75_2
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_2
