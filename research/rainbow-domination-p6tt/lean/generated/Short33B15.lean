import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test15 : smallCheck 3 3 22 32 480 := by decide +kernel
theorem Short33test16 : smallCheck 3 3 22 32 512 := by decide +kernel
theorem Short33test17 : smallCheck 3 3 22 32 544 := by decide +kernel
end Rainbow
