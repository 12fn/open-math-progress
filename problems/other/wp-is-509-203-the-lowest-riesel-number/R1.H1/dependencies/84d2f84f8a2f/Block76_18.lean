import Solo76_18
import Block76_17
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_18 : Reach 65531 3629342 908288 (scaled 65531 3629342 (atIndex mm76_18 28)) := by
  apply spin_append (i:=28) (B:=512) reach76_17
  · exact segment76_18
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_18
