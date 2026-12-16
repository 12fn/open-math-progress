import Solo74_5
import Block74_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_5 : Reach 428639 3506452 297984 (scaled 428639 3506452 (atIndex mm74_5 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_4
  · exact segment74_5
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_5
