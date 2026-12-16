import Solo72_13
import Block72_12
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_13 : Reach 113983 3201175 698880 (scaled 113983 3201175 (atIndex mm72_13 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_12
  · exact segment72_13
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_13
