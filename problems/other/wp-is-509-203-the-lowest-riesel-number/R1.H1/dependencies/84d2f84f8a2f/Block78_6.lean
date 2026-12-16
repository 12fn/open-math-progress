import Solo78_6
import Block78_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach78_6 : Reach 123547 3804809 347648 (scaled 123547 3804809 (atIndex mm78_6 97)) := by
  apply spin_append (i:=97) (B:=512) reach78_5
  · exact segment78_6
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach78_6
