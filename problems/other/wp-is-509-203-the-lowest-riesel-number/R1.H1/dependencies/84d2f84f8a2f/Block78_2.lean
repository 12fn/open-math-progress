import Solo78_2
import Block78_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach78_2 : Reach 123547 3804809 148992 (scaled 123547 3804809 (atIndex mm78_2 97)) := by
  apply spin_append (i:=97) (B:=512) reach78_1
  · exact segment78_2
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach78_2
