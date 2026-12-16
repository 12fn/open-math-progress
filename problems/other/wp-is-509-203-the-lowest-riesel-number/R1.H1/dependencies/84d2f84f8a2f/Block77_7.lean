import Solo77_7
import Block77_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_7 : Reach 415267 3771929 397312 (scaled 415267 3771929 (atIndex mm77_7 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_6
  · exact segment77_7
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_7
