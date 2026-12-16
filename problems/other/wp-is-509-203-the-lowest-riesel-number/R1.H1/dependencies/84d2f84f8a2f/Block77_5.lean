import Solo77_5
import Block77_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_5 : Reach 415267 3771929 297984 (scaled 415267 3771929 (atIndex mm77_5 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_4
  · exact segment77_5
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_5
