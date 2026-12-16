import Solo78_5
import Block78_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach78_5 : Reach 123547 3804809 297984 (scaled 123547 3804809 (atIndex mm78_5 97)) := by
  apply spin_append (i:=97) (B:=512) reach78_4
  · exact segment78_5
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach78_5
