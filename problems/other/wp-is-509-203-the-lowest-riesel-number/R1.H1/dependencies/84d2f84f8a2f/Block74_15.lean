import Solo74_15
import Block74_14
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_15 : Reach 428639 3506452 794624 (scaled 428639 3506452 (atIndex mm74_15 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_14
  · exact segment74_15
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_15
