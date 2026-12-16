import Solo72_11
import Block72_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_11 : Reach 113983 3201175 599040 (scaled 113983 3201175 (atIndex mm72_11 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_10
  · exact segment72_11
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_11
