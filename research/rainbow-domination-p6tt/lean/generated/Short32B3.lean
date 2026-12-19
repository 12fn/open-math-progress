import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short32test3 : smallCheck 3 2 15 64 192 := by decide +kernel
end Rainbow
