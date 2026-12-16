import Solo74_1
import Block74_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_1 : Reach 428639 3506452 99328 (scaled 428639 3506452 (atIndex mm74_1 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_0
  · exact segment74_1
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_1
