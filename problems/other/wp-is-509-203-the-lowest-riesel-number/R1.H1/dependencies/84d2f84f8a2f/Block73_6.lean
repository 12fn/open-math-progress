import Solo73_6
import Block73_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_6 : Reach 191249 3417696 347648 (scaled 191249 3417696 (atIndex mm73_6 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_5
  · exact segment73_6
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_6
