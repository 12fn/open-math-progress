import Solo78_3
import Block78_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach78_3 : Reach 123547 3804809 198656 (scaled 123547 3804809 (atIndex mm78_3 97)) := by
  apply spin_append (i:=97) (B:=512) reach78_2
  · exact segment78_3
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach78_3
