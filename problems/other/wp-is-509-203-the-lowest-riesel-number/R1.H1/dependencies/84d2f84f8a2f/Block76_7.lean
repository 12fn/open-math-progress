import Solo76_7
import Block76_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_7 : Reach 65531 3629342 397312 (scaled 65531 3629342 (atIndex mm76_7 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_6
  · exact segment76_7
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_7
