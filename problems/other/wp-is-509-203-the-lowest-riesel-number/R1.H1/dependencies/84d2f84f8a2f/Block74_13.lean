import Solo74_13
import Block74_12
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_13 : Reach 428639 3506452 695296 (scaled 428639 3506452 (atIndex mm74_13 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_12
  · exact segment74_13
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_13
