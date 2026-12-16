import Solo76_12
import Block76_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_12 : Reach 65531 3629342 645632 (scaled 65531 3629342 (atIndex mm76_12 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_11
  · exact segment76_12
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_12
