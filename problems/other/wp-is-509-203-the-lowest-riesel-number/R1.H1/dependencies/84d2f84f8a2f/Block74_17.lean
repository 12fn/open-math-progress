import Solo74_17
import Block74_16
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_17 : Reach 428639 3506452 877568 (scaled 428639 3506452 (atIndex mm74_17 65)) := by
  apply spin_append (i:=65) (B:=512) reach74_16
  · exact segment74_17
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_17
