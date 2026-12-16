import Solo72_15
import Block72_14
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_15 : Reach 113983 3201175 798720 (scaled 113983 3201175 (atIndex mm72_15 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_14
  · exact segment72_15
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_15
