import Solo73_7
import Block73_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_7 : Reach 191249 3417696 397312 (scaled 191249 3417696 (atIndex mm73_7 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_6
  · exact segment73_7
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_7
