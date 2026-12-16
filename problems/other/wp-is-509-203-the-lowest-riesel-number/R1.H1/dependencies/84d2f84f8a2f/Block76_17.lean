import Solo76_17
import Block76_16
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach76_17 : Reach 65531 3629342 893952 (scaled 65531 3629342 (atIndex mm76_17 97)) := by
  apply spin_append (i:=97) (B:=512) reach76_16
  · exact segment76_17
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach76_17
