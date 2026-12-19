import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short22test0 : smallCheck 2 2 11 64 0 := by decide +kernel
theorem Short22test1 : smallCheck 2 2 11 64 64 := by decide +kernel
end Rainbow
