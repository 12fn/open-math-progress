import Solo72_8
import Block72_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_8 : Reach 113983 3201175 449280 (scaled 113983 3201175 (atIndex mm72_8 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_7
  · exact segment72_8
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_8
