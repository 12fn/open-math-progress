import Solo66_6
import Block66_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_6 : Reach 196597 2178109 344960 (scaled 196597 2178109 (atIndex mm66_6 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_5
  · exact segment66_6
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach66_6
