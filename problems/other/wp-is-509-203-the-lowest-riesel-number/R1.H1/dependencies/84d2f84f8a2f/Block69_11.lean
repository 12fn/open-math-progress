import Solo69_11
import Block69_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_11 : Reach 275293 2335007 588672 (scaled 275293 2335007 (atIndex mm69_11 52)) := by
  apply spin_append (i:=52) (B:=896) reach69_10
  · exact segment69_11
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach69_11
