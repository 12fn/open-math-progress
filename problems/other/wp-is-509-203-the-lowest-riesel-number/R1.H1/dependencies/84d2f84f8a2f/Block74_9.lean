import Solo74_9
import Block74_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_9 : Reach 428639 3506452 496640 (scaled 428639 3506452 (atIndex mm74_9 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_8
  · exact segment74_9
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_9
