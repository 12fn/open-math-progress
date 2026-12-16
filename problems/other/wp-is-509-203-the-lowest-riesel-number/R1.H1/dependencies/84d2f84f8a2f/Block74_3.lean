import Solo74_3
import Block74_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_3 : Reach 428639 3506452 198656 (scaled 428639 3506452 (atIndex mm74_3 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_2
  · exact segment74_3
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_3
