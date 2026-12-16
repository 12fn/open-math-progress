import Solo76_9
import Block76_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_9 : Reach 65531 3629342 496640 (scaled 65531 3629342 (atIndex mm76_9 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_8
  · exact segment76_9
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_9
