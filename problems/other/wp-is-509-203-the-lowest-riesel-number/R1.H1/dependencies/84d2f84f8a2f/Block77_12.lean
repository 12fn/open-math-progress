import Solo77_12
import Block77_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_12 : Reach 415267 3771929 645632 (scaled 415267 3771929 (atIndex mm77_12 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_11
  · exact segment77_12
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_12
