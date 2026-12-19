import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test21 : smallCheck 3 3 22 32 672 := by decide +kernel
theorem Short33test22 : smallCheck 3 3 22 32 704 := by decide +kernel
theorem Short33test23 : smallCheck 3 3 22 32 736 := by decide +kernel
end Rainbow
