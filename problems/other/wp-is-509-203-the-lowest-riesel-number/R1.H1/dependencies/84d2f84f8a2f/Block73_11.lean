import Solo73_11
import Block73_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_11 : Reach 191249 3417696 595968 (scaled 191249 3417696 (atIndex mm73_11 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_10
  · exact segment73_11
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_11
