import Solo74_8
import Block74_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_8 : Reach 428639 3506452 446976 (scaled 428639 3506452 (atIndex mm74_8 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_7
  · exact segment74_8
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_8
