import Solo73_5
import Block73_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_5 : Reach 191249 3417696 297984 (scaled 191249 3417696 (atIndex mm73_5 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_4
  · exact segment73_5
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_5
