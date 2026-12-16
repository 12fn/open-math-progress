import Solo73_1
import Block73_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_1 : Reach 191249 3417696 99328 (scaled 191249 3417696 (atIndex mm73_1 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_0
  · exact segment73_1
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_1
