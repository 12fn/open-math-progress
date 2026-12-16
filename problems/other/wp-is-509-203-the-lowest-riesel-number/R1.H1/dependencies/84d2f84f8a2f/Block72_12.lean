import Solo72_12
import Block72_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_12 : Reach 113983 3201175 648960 (scaled 113983 3201175 (atIndex mm72_12 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_11
  · exact segment72_12
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_12
