import Solo73_13
import Block73_12
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_13 : Reach 191249 3417696 695296 (scaled 191249 3417696 (atIndex mm73_13 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_12
  · exact segment73_13
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_13
