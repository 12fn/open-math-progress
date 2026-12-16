import Solo67_10
import Block67_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_10 : Reach 114487 2198389 542080 (scaled 114487 2198389 (atIndex mm67_10 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_9
  · exact segment67_10
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach67_10
