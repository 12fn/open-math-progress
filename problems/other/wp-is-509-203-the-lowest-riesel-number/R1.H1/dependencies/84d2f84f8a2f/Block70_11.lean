import Solo70_11
import Block70_10
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_11 : Reach 26773 2465343 599040 (scaled 26773 2465343 (atIndex mm70_11 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_10
  · exact segment70_11
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach70_11
