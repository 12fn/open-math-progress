import Solo77_11
import Block77_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_11 : Reach 415267 3771929 595968 (scaled 415267 3771929 (atIndex mm77_11 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_10
  · exact segment77_11
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_11
