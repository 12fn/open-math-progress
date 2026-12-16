import Solo77_9
import Block77_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_9 : Reach 415267 3771929 496640 (scaled 415267 3771929 (atIndex mm77_9 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_8
  · exact segment77_9
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_9
