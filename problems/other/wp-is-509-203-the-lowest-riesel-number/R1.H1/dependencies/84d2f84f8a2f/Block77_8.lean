import Solo77_8
import Block77_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_8 : Reach 415267 3771929 446976 (scaled 415267 3771929 (atIndex mm77_8 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_7
  · exact segment77_8
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_8
