import Solo77_2
import Block77_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach77_2 : Reach 415267 3771929 148992 (scaled 415267 3771929 (atIndex mm77_2 97)) := by
  apply spin_append (i:=97) (B:=512) reach77_1
  · exact segment77_2
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach77_2
