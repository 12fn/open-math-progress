import Solo74_14
import Block74_13
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_14 : Reach 428639 3506452 744960 (scaled 428639 3506452 (atIndex mm74_14 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_13
  · exact segment74_14
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_14
