import Solo66_10
import Block66_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_10 : Reach 196597 2178109 542080 (scaled 196597 2178109 (atIndex mm66_10 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_9
  · exact segment66_10
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach66_10
