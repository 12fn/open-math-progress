import Solo74_4
import Block74_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_4 : Reach 428639 3506452 248320 (scaled 428639 3506452 (atIndex mm74_4 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_3
  · exact segment74_4
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_4
