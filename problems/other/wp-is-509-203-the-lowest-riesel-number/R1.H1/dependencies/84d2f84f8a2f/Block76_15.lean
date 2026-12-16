import Solo76_15
import Block76_14
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_15 : Reach 65531 3629342 794624 (scaled 65531 3629342 (atIndex mm76_15 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_14
  · exact segment76_15
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_15
