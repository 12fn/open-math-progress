import Solo72_5
import Block72_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_5 : Reach 113983 3201175 299520 (scaled 113983 3201175 (atIndex mm72_5 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_4
  · exact segment72_5
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_5
