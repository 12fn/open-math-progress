import Small
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem Short33test39 : smallCheck 3 3 22 32 1248 := by decide +kernel
theorem Short33test40 : smallCheck 3 3 22 32 1280 := by decide +kernel
end Rainbow
