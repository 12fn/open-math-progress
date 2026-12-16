import Solo66_11
import Block66_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_11 : Reach 196597 2178109 549248 (scaled 196597 2178109 (atIndex mm66_11 8)) := by
  apply spin_append (i:=8) (B:=896) reach66_10
  · exact segment66_11
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach66_11
