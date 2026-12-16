import Solo70_10
import Block70_9
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_10 : Reach 26773 2465343 549120 (scaled 26773 2465343 (atIndex mm70_10 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_9
  · exact segment70_10
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach70_10
