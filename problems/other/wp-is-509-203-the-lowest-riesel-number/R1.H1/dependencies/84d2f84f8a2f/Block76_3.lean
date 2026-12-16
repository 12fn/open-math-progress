import Solo76_3
import Block76_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_3 : Reach 65531 3629342 198656 (scaled 65531 3629342 (atIndex mm76_3 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_2
  · exact segment76_3
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_3
