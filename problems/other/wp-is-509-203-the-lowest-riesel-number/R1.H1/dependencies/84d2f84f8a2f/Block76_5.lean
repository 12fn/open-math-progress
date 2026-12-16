import Solo76_5
import Block76_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_5 : Reach 65531 3629342 297984 (scaled 65531 3629342 (atIndex mm76_5 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_4
  · exact segment76_5
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_5
