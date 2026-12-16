import Solo71_13
import Block71_12
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_13 : Reach 342673 2639439 664320 (scaled 342673 2639439 (atIndex mm71_13 20)) := by
  apply spin_append (i:=20) (B:=768) reach71_12
  · exact segment71_13
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach71_13
