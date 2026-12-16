import Solo67_9
import Block67_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_9 : Reach 114487 2198389 492800 (scaled 114487 2198389 (atIndex mm67_9 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_8
  · exact segment67_9
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach67_9
