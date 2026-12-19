import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short23test3 : smallCheck 2 3 18 64 192 := by decide +kernel
theorem Short23test4 : smallCheck 2 3 18 64 256 := by decide +kernel
theorem Short23test5 : smallCheck 2 3 18 64 320 := by decide +kernel
end Rainbow
