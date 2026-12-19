import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test18 : smallCheck 3 3 22 32 576 := by decide +kernel
theorem Short33test19 : smallCheck 3 3 22 32 608 := by decide +kernel
theorem Short33test20 : smallCheck 3 3 22 32 640 := by decide +kernel
end Rainbow
