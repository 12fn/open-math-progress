import Solo75_17
import Block75_16
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_17 : Reach 485767 3609357 893952 (scaled 485767 3609357 (atIndex mm75_17 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_16
  · exact segment75_17
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach75_17
