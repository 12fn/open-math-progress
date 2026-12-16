import Solo66_7
import Block66_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_7 : Reach 196597 2178109 394240 (scaled 196597 2178109 (atIndex mm66_7 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_6
  · exact segment66_7
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach66_7
