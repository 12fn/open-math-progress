import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test24 : smallCheck 3 3 22 32 768 := by decide +kernel
theorem Short33test25 : smallCheck 3 3 22 32 800 := by decide +kernel
theorem Short33test26 : smallCheck 3 3 22 32 832 := by decide +kernel
end Rainbow
