import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test30 : smallCheck 3 3 22 32 960 := by decide +kernel
theorem Short33test31 : smallCheck 3 3 22 32 992 := by decide +kernel
theorem Short33test32 : smallCheck 3 3 22 32 1024 := by decide +kernel
end Rainbow
