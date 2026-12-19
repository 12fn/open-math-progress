import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test6 : smallCheck 3 3 22 32 192 := by decide +kernel
theorem Short33test7 : smallCheck 3 3 22 32 224 := by decide +kernel
theorem Short33test8 : smallCheck 3 3 22 32 256 := by decide +kernel
end Rainbow
