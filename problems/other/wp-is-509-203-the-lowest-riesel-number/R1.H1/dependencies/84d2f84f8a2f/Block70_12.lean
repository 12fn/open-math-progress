import Solo70_12
import Block70_11
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_12 : Reach 26773 2465343 621312 (scaled 26773 2465343 (atIndex mm70_12 29)) := by
  apply spin_append (i:=29) (B:=768) reach70_11
  · exact segment70_12
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach70_12
