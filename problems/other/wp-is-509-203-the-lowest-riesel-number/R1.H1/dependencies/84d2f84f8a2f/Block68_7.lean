import Solo68_7
import Block68_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_7 : Reach 450457 2307905 394240 (scaled 450457 2307905 (atIndex mm68_7 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_6
  · exact segment68_7
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach68_7
