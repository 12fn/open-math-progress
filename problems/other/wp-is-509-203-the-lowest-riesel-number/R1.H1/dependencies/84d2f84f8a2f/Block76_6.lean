import Solo76_6
import Block76_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_6 : Reach 65531 3629342 347648 (scaled 65531 3629342 (atIndex mm76_6 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_5
  · exact segment76_6
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_6
