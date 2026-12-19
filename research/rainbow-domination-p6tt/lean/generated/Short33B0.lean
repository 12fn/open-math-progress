import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test0 : smallCheck 3 3 22 32 0 := by decide +kernel
theorem Short33test1 : smallCheck 3 3 22 32 32 := by decide +kernel
theorem Short33test2 : smallCheck 3 3 22 32 64 := by decide +kernel
end Rainbow
