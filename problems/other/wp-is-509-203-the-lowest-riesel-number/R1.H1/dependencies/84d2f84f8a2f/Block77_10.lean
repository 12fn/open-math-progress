import Solo77_10
import Block77_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_10 : Reach 415267 3771929 546304 (scaled 415267 3771929 (atIndex mm77_10 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_9
  · exact segment77_10
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_10
