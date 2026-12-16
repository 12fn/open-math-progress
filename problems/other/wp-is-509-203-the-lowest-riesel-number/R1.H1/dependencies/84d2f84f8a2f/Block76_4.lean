import Solo76_4
import Block76_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_4 : Reach 65531 3629342 248320 (scaled 65531 3629342 (atIndex mm76_4 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_3
  · exact segment76_4
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_4
