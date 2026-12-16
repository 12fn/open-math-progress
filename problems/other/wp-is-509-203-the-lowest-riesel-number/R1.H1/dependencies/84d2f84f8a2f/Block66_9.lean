import Solo66_9
import Block66_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_9 : Reach 196597 2178109 492800 (scaled 196597 2178109 (atIndex mm66_9 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_8
  · exact segment66_9
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach66_9
