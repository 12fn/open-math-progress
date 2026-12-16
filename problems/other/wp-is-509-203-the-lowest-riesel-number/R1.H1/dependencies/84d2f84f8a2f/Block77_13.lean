import Solo77_13
import Block77_12
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_13 : Reach 415267 3771929 695296 (scaled 415267 3771929 (atIndex mm77_13 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_12
  · exact segment77_13
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_13
