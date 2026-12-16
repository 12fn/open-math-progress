import Solo72_14
import Block72_13
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_14 : Reach 113983 3201175 748800 (scaled 113983 3201175 (atIndex mm72_14 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_13
  · exact segment72_14
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_14
