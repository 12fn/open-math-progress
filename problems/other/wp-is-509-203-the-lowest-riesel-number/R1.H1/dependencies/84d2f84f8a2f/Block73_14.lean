import Solo73_14
import Block73_13
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_14 : Reach 191249 3417696 744960 (scaled 191249 3417696 (atIndex mm73_14 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_13
  · exact segment73_14
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_14
