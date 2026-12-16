import Solo75_1
import Block75_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_1 : Reach 485767 3609357 99328 (scaled 485767 3609357 (atIndex mm75_1 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_0
  · exact segment75_1
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_1
