import Solo76_13
import Block76_12
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_13 : Reach 65531 3629342 695296 (scaled 65531 3629342 (atIndex mm76_13 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_12
  · exact segment76_13
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_13
