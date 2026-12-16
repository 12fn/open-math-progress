import Solo76_10
import Block76_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_10 : Reach 65531 3629342 546304 (scaled 65531 3629342 (atIndex mm76_10 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_9
  · exact segment76_10
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_10
