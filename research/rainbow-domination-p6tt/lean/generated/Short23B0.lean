import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short23test0 : smallCheck 2 3 18 64 0 := by decide +kernel
theorem Short23test1 : smallCheck 2 3 18 64 64 := by decide +kernel
theorem Short23test2 : smallCheck 2 3 18 64 128 := by decide +kernel
end Rainbow
