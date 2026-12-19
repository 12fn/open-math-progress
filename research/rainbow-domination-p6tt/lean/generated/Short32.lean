import Short32B0
import Short32B3
namespace Rainbow
set_option maxHeartbeats 0
theorem short32 {w : ℕ} (g : Grid 3 (6*2) 2 w) : f3 2 ≤ w := by
  apply small_sound (m := 64) (h := 15) (by decide) (by decide) _ g
  intro z; fin_cases z
  · exact Short32test0
  · exact Short32test1
  · exact Short32test2
  · exact Short32test3
end Rainbow
