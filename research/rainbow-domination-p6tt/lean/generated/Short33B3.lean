import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test3 : smallCheck 3 3 22 32 96 := by decide +kernel
theorem Short33test4 : smallCheck 3 3 22 32 128 := by decide +kernel
theorem Short33test5 : smallCheck 3 3 22 32 160 := by decide +kernel
end Rainbow
