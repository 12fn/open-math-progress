import Solo71_12
import Block71_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_12 : Reach 342673 2639439 648960 (scaled 342673 2639439 (atIndex mm71_12 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_11
  · exact segment71_12
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach71_12
