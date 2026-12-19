import Short33B0
import Short33B3
import Short33B6
import Short33B9
import Short33B12
import Short33B15
import Short33B18
import Short33B21
import Short33B24
import Short33B27
import Short33B30
import Short33B33
import Short33B36
import Short33B39
namespace Rainbow
set_option maxHeartbeats 0
theorem short33 {w : ℕ} (g : Grid 3 (6*3) 3 w) : f3 3 ≤ w := by
  apply small_sound (m := 32) (h := 22) (by decide) (by decide) _ g
  intro z; fin_cases z
  · exact Short33test0
  · exact Short33test1
  · exact Short33test2
  · exact Short33test3
  · exact Short33test4
  · exact Short33test5
  · exact Short33test6
  · exact Short33test7
  · exact Short33test8
  · exact Short33test9
  · exact Short33test10
  · exact Short33test11
  · exact Short33test12
  · exact Short33test13
  · exact Short33test14
  · exact Short33test15
  · exact Short33test16
  · exact Short33test17
  · exact Short33test18
  · exact Short33test19
  · exact Short33test20
  · exact Short33test21
  · exact Short33test22
  · exact Short33test23
  · exact Short33test24
  · exact Short33test25
  · exact Short33test26
  · exact Short33test27
  · exact Short33test28
  · exact Short33test29
  · exact Short33test30
  · exact Short33test31
  · exact Short33test32
  · exact Short33test33
  · exact Short33test34
  · exact Short33test35
  · exact Short33test36
  · exact Short33test37
  · exact Short33test38
  · exact Short33test39
  · exact Short33test40
end Rainbow
