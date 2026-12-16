import Solo68_8
import Block68_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_8 : Reach 450457 2307905 443520 (scaled 450457 2307905 (atIndex mm68_8 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_7
  · exact segment68_8
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach68_8
