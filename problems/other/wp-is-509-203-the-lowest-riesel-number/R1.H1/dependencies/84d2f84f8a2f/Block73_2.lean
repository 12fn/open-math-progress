import Solo73_2
import Block73_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_2 : Reach 191249 3417696 148992 (scaled 191249 3417696 (atIndex mm73_2 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_1
  · exact segment73_2
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach73_2
