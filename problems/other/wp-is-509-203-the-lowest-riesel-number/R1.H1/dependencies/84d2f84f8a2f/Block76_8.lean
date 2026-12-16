import Solo76_8
import Block76_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_8 : Reach 65531 3629342 446976 (scaled 65531 3629342 (atIndex mm76_8 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_7
  · exact segment76_8
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_8
