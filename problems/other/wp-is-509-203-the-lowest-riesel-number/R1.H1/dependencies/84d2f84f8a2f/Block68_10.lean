import Solo68_10
import Block68_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_10 : Reach 450457 2307905 542080 (scaled 450457 2307905 (atIndex mm68_10 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_9
  · exact segment68_10
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach68_10
