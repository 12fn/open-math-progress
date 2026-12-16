import Solo66_8
import Block66_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_8 : Reach 196597 2178109 443520 (scaled 196597 2178109 (atIndex mm66_8 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_7
  · exact segment66_8
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach66_8
