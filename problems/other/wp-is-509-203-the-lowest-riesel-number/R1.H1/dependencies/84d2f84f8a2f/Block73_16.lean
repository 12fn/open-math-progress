import Solo73_16
import Block73_15
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_16 : Reach 191249 3417696 844288 (scaled 191249 3417696 (atIndex mm73_16 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_15
  · exact segment73_16
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_16
