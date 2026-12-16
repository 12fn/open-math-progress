import Solo72_6
import Block72_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_6 : Reach 113983 3201175 349440 (scaled 113983 3201175 (atIndex mm72_6 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_5
  · exact segment72_6
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_6
