import Solo74_2
import Block74_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_2 : Reach 428639 3506452 148992 (scaled 428639 3506452 (atIndex mm74_2 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_1
  · exact segment74_2
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_2
