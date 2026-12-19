import Short22B0
namespace Rainbow
set_option maxHeartbeats 0
theorem short22 {w : ℕ} (g : Grid 2 (6*2) 2 w) : f2 2 ≤ w := by
  apply small_sound (m := 64) (h := 11) (by decide) (by decide) _ g
  intro z; fin_cases z
  · exact Short22test0
  · exact Short22test1
end Rainbow
