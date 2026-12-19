import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short32test0 : smallCheck 3 2 15 64 0 := by decide +kernel
theorem Short32test1 : smallCheck 3 2 15 64 64 := by decide +kernel
theorem Short32test2 : smallCheck 3 2 15 64 128 := by decide +kernel
end Rainbow
