import Solo73_8
import Block73_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_8 : Reach 191249 3417696 446976 (scaled 191249 3417696 (atIndex mm73_8 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_7
  · exact segment73_8
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_8
