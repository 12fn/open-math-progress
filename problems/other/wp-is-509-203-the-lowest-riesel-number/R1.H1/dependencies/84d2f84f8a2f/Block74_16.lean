import Solo74_16
import Block74_15
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_16 : Reach 428639 3506452 844288 (scaled 428639 3506452 (atIndex mm74_16 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_15
  · exact segment74_16
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_16
