import Solo73_3
import Block73_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_3 : Reach 191249 3417696 198656 (scaled 191249 3417696 (atIndex mm73_3 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_2
  · exact segment73_3
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_3
