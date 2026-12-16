import Solo74_10
import Block74_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_10 : Reach 428639 3506452 546304 (scaled 428639 3506452 (atIndex mm74_10 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_9
  · exact segment74_10
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_10
