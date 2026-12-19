import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test33 : smallCheck 3 3 22 32 1056 := by decide +kernel
theorem Short33test34 : smallCheck 3 3 22 32 1088 := by decide +kernel
theorem Short33test35 : smallCheck 3 3 22 32 1120 := by decide +kernel
end Rainbow
