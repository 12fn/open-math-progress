import Solo67_11
import Block67_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_11 : Reach 114487 2198389 553728 (scaled 114487 2198389 (atIndex mm67_11 13)) := by
  apply spin_append (i:=13) (B:=896) reach67_10
  · exact segment67_11
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach67_11
