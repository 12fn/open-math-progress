import Solo74_7
import Block74_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_7 : Reach 428639 3506452 397312 (scaled 428639 3506452 (atIndex mm74_7 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_6
  · exact segment74_7
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_7
