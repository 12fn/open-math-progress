import Solo73_12
import Block73_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_12 : Reach 191249 3417696 645632 (scaled 191249 3417696 (atIndex mm73_12 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_11
  · exact segment73_12
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_12
