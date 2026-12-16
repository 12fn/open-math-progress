import Solo72_7
import Block72_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_7 : Reach 113983 3201175 399360 (scaled 113983 3201175 (atIndex mm72_7 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_6
  · exact segment72_7
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_7
