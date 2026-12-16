import Solo73_10
import Block73_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_10 : Reach 191249 3417696 546304 (scaled 191249 3417696 (atIndex mm73_10 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_9
  · exact segment73_10
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_10
