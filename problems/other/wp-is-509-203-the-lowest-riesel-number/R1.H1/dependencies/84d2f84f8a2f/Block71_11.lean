import Solo71_11
import Block71_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_11 : Reach 342673 2639439 599040 (scaled 342673 2639439 (atIndex mm71_11 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_10
  · exact segment71_11
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach71_11
