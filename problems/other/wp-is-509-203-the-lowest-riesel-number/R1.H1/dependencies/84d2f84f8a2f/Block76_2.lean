import Solo76_2
import Block76_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_2 : Reach 65531 3629342 148992 (scaled 65531 3629342 (atIndex mm76_2 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_1
  · exact segment76_2
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_2
