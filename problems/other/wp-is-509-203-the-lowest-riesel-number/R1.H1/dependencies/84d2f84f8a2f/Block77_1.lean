import Solo77_1
import Block77_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_1 : Reach 415267 3771929 99328 (scaled 415267 3771929 (atIndex mm77_1 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_0
  · exact segment77_1
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_1
