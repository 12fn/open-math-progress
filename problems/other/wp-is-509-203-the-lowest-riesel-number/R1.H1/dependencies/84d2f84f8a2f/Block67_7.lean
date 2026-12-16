import Solo67_7
import Block67_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_7 : Reach 114487 2198389 394240 (scaled 114487 2198389 (atIndex mm67_7 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_6
  · exact segment67_7
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach67_7
