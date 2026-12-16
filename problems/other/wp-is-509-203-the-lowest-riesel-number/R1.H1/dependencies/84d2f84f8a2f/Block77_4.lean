import Solo77_4
import Block77_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_4 : Reach 415267 3771929 248320 (scaled 415267 3771929 (atIndex mm77_4 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_3
  · exact segment77_4
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_4
