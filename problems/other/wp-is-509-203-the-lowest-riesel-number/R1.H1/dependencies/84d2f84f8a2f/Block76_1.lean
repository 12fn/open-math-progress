import Solo76_1
import Block76_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_1 : Reach 65531 3629342 99328 (scaled 65531 3629342 (atIndex mm76_1 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_0
  · exact segment76_1
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_1
