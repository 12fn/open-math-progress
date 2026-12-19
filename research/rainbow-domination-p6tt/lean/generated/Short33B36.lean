import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test36 : smallCheck 3 3 22 32 1152 := by decide +kernel
theorem Short33test37 : smallCheck 3 3 22 32 1184 := by decide +kernel
theorem Short33test38 : smallCheck 3 3 22 32 1216 := by decide +kernel
end Rainbow
