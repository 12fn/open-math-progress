import Solo74_11
import Block74_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_11 : Reach 428639 3506452 595968 (scaled 428639 3506452 (atIndex mm74_11 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_10
  · exact segment74_11
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_11
