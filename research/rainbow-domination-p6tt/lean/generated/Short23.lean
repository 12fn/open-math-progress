import Short23B0
import Short23B3
import Short23B6
import Short23B9
namespace Rainbow
set_option maxHeartbeats 0
theorem short23 {w : ℕ} (g : Grid 2 (6*3) 3 w) : f2 3 ≤ w := by
  apply small_sound (m := 64) (h := 18) (by decide) (by decide) _ g
  intro z; fin_cases z
  · exact Short23test0
  · exact Short23test1
  · exact Short23test2
  · exact Short23test3
  · exact Short23test4
  · exact Short23test5
  · exact Short23test6
  · exact Short23test7
  · exact Short23test8
  · exact Short23test9
end Rainbow
