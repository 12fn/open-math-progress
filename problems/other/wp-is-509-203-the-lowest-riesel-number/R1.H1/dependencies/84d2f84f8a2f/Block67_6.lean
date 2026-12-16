import Solo67_6
import Block67_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_6 : Reach 114487 2198389 344960 (scaled 114487 2198389 (atIndex mm67_6 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_5
  · exact segment67_6
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach67_6
