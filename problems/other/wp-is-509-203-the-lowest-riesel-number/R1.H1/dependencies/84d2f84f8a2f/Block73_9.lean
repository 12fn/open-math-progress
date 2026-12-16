import Solo73_9
import Block73_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_9 : Reach 191249 3417696 496640 (scaled 191249 3417696 (atIndex mm73_9 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_8
  · exact segment73_9
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_9
