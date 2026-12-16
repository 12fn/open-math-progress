import Solo74_6
import Block74_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_6 : Reach 428639 3506452 347648 (scaled 428639 3506452 (atIndex mm74_6 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_5
  · exact segment74_6
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach74_6
