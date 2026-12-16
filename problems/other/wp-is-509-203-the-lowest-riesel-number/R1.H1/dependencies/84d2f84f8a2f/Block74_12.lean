import Solo74_12
import Block74_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_12 : Reach 428639 3506452 645632 (scaled 428639 3506452 (atIndex mm74_12 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_11
  · exact segment74_12
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_12
