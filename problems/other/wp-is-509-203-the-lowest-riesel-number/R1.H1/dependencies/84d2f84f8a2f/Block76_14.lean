import Solo76_14
import Block76_13
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_14 : Reach 65531 3629342 744960 (scaled 65531 3629342 (atIndex mm76_14 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_13
  · exact segment76_14
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_14
