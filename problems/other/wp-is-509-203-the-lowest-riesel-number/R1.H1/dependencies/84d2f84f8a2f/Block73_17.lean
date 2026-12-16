import Solo73_17
import Block73_16
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_17 : Reach 191249 3417696 855552 (scaled 191249 3417696 (atIndex mm73_17 22)) := by
  apply spin_append (i:=22) (B:=512) reach73_16
  · exact segment73_17
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_17
