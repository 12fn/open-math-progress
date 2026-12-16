import Solo77_6
import Block77_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_6 : Reach 415267 3771929 347648 (scaled 415267 3771929 (atIndex mm77_6 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_5
  · exact segment77_6
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_6
