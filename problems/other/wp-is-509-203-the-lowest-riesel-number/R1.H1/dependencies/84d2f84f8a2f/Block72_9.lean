import Solo72_9
import Block72_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_9 : Reach 113983 3201175 499200 (scaled 113983 3201175 (atIndex mm72_9 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_8
  · exact segment72_9
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_9
