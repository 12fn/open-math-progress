import Solo68_9
import Block68_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_9 : Reach 450457 2307905 492800 (scaled 450457 2307905 (atIndex mm68_9 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_8
  · exact segment68_9
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach68_9
