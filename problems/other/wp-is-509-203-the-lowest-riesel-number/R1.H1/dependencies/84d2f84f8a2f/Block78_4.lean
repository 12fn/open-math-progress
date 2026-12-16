import Solo78_4
import Block78_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach78_4 : Reach 123547 3804809 248320 (scaled 123547 3804809 (atIndex mm78_4 97)) := by
  apply spin_append (i:=97) (B:=512) reach78_3
  · exact segment78_4
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach78_4
