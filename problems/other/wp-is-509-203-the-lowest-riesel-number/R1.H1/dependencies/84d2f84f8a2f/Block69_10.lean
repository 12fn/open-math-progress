import Solo69_10
import Block69_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_10 : Reach 275293 2335007 542080 (scaled 275293 2335007 (atIndex mm69_10 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_9
  · exact segment69_10
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach69_10
