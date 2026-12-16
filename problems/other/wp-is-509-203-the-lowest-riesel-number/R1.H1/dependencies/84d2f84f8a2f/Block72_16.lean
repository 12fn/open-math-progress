import Solo72_16
import Block72_15
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_16 : Reach 113983 3201175 801280 (scaled 113983 3201175 (atIndex mm72_16 4)) := by
  apply spin_append (i:=4) (B:=640) reach72_15
  · exact segment72_16
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_16
