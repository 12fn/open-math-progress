import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test12 : smallCheck 3 3 22 32 384 := by decide +kernel
theorem Short33test13 : smallCheck 3 3 22 32 416 := by decide +kernel
theorem Short33test14 : smallCheck 3 3 22 32 448 := by decide +kernel
end Rainbow
