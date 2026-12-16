import Solo71_10
import Block71_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_10 : Reach 342673 2639439 549120 (scaled 342673 2639439 (atIndex mm71_10 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_9
  · exact segment71_10
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach71_10
