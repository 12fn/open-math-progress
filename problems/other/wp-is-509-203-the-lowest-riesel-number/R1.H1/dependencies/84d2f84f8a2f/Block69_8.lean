import Solo69_8
import Block69_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_8 : Reach 275293 2335007 443520 (scaled 275293 2335007 (atIndex mm69_8 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_7
  · exact segment69_8
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach69_8
