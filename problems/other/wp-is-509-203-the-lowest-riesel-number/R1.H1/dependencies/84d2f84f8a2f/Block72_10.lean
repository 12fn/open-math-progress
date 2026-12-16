import Solo72_10
import Block72_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_10 : Reach 113983 3201175 549120 (scaled 113983 3201175 (atIndex mm72_10 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_9
  · exact segment72_10
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_10
