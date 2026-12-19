import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test27 : smallCheck 3 3 22 32 864 := by decide +kernel
theorem Short33test28 : smallCheck 3 3 22 32 896 := by decide +kernel
theorem Short33test29 : smallCheck 3 3 22 32 928 := by decide +kernel
end Rainbow
