import Solo70_9
import Block70_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_9 : Reach 26773 2465343 499200 (scaled 26773 2465343 (atIndex mm70_9 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_8
  · exact segment70_9
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach70_9
