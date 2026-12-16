import Solo69_7
import Block69_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_7 : Reach 275293 2335007 394240 (scaled 275293 2335007 (atIndex mm69_7 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_6
  · exact segment69_7
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach69_7
