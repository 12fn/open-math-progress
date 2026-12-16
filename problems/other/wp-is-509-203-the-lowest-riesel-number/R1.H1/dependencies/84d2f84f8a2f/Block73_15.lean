import Solo73_15
import Block73_14
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_15 : Reach 191249 3417696 794624 (scaled 191249 3417696 (atIndex mm73_15 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_14
  · exact segment73_15
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_15
