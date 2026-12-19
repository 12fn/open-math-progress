import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short23test6 : smallCheck 2 3 18 64 384 := by decide +kernel
theorem Short23test7 : smallCheck 2 3 18 64 448 := by decide +kernel
theorem Short23test8 : smallCheck 2 3 18 64 512 := by decide +kernel
end Rainbow
