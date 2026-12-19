import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test9 : smallCheck 3 3 22 32 288 := by decide +kernel
theorem Short33test10 : smallCheck 3 3 22 32 320 := by decide +kernel
theorem Short33test11 : smallCheck 3 3 22 32 352 := by decide +kernel
end Rainbow
