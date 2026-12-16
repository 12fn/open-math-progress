import Solo76_16
import Block76_15
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_16 : Reach 65531 3629342 844288 (scaled 65531 3629342 (atIndex mm76_16 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_15
  · exact segment76_16
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_16
