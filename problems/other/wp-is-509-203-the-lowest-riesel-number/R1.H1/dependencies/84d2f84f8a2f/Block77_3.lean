import Solo77_3
import Block77_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_3 : Reach 415267 3771929 198656 (scaled 415267 3771929 (atIndex mm77_3 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_2
  · exact segment77_3
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_3
