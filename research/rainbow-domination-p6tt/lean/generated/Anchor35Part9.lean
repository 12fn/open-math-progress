import Anchor35Data
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Anchor35
theorem test9Guard : Guard 3 19 6 x9 := by decide +kernel
theorem test9C0 : Check 19 6 1 6 [] x9 x4 (0 : D 3) := by decide +kernel
theorem test9C1 : Check 19 6 1 6 [] x9 x4 (1 : D 3) := by decide +kernel
theorem test9C2 : Check 19 6 1 6 [] x9 x4 (2 : D 3) := by decide +kernel
theorem test9C3 : Check 19 6 1 6 [] x9 x4 (3 : D 3) := by decide +kernel
theorem test9C4 : Check 19 6 1 6 [] x9 x4 (4 : D 3) := by decide +kernel
theorem test9C5 : Check 19 6 1 6 [] x9 x4 (5 : D 3) := by decide +kernel
theorem test9Bound : Bound (k := 3) 1 6 [] (level 19 x9) (level 19 x4) := by
  apply check_sound (p := 6) (by decide) test9Guard
  intro c; fin_cases c
  · exact test9C0
  · exact test9C1
  · exact test9C2
  · exact test9C3
  · exact test9C4
  · exact test9C5
end Anchor35
end Rainbow
