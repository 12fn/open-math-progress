import Solo78_1
import Block78_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach78_1 : Reach 123547 3804809 99328 (scaled 123547 3804809 (atIndex mm78_1 97)) := by
  apply spin_append (i:=97) (B:=512) reach78_0
  · exact segment78_1
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach78_1
