import Solo67_8
import Block67_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_8 : Reach 114487 2198389 443520 (scaled 114487 2198389 (atIndex mm67_8 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_7
  · exact segment67_8
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach67_8
