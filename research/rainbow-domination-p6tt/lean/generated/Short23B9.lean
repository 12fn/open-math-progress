import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short23test9 : smallCheck 2 3 18 64 576 := by decide +kernel
end Rainbow
