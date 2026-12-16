import Solo68_11
import Block68_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_11 : Reach 450457 2307905 581504 (scaled 450457 2307905 (atIndex mm68_11 44)) := by
  apply spin_append (i:=44) (B:=896) reach68_10
  · exact segment68_11
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach68_11
