import Solo73_4
import Block73_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_4 : Reach 191249 3417696 248320 (scaled 191249 3417696 (atIndex mm73_4 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_3
  · exact segment73_4
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_4
