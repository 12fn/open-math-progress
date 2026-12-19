import Anchor37Data
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Anchor37
theorem test0Guard : Guard 3 19 6 x0 := by decide +kernel
theorem test0C0 : Check 19 6 1 6 [] x0 x1 (0 : D 3) := by decide +kernel
theorem test0C1 : Check 19 6 1 6 [] x0 x1 (1 : D 3) := by decide +kernel
theorem test0C2 : Check 19 6 1 6 [] x0 x1 (2 : D 3) := by decide +kernel
theorem test0C3 : Check 19 6 1 6 [] x0 x1 (3 : D 3) := by decide +kernel
theorem test0C4 : Check 19 6 1 6 [] x0 x1 (4 : D 3) := by decide +kernel
theorem test0C5 : Check 19 6 1 6 [] x0 x1 (5 : D 3) := by decide +kernel
theorem test0Bound : Bound (k := 3) 1 6 [] (level 19 x0) (level 19 x1) := by
  apply check_sound (p := 6) (by decide) test0Guard
  intro c; fin_cases c
  · exact test0C0
  · exact test0C1
  · exact test0C2
  · exact test0C3
  · exact test0C4
  · exact test0C5
theorem test1Guard : Guard 3 19 6 x1 := by decide +kernel
theorem test1C0 : Check 19 6 1 6 [] x1 x2 (0 : D 3) := by decide +kernel
theorem test1C1 : Check 19 6 1 6 [] x1 x2 (1 : D 3) := by decide +kernel
theorem test1C2 : Check 19 6 1 6 [] x1 x2 (2 : D 3) := by decide +kernel
theorem test1C3 : Check 19 6 1 6 [] x1 x2 (3 : D 3) := by decide +kernel
theorem test1C4 : Check 19 6 1 6 [] x1 x2 (4 : D 3) := by decide +kernel
theorem test1C5 : Check 19 6 1 6 [] x1 x2 (5 : D 3) := by decide +kernel
theorem test1Bound : Bound (k := 3) 1 6 [] (level 19 x1) (level 19 x2) := by
  apply check_sound (p := 6) (by decide) test1Guard
  intro c; fin_cases c
  · exact test1C0
  · exact test1C1
  · exact test1C2
  · exact test1C3
  · exact test1C4
  · exact test1C5
theorem test2Guard : Guard 3 19 6 x2 := by decide +kernel
theorem test2C0 : Check 19 6 1 6 [] x2 x3 (0 : D 3) := by decide +kernel
theorem test2C1 : Check 19 6 1 6 [] x2 x3 (1 : D 3) := by decide +kernel
theorem test2C2 : Check 19 6 1 6 [] x2 x3 (2 : D 3) := by decide +kernel
theorem test2C3 : Check 19 6 1 6 [] x2 x3 (3 : D 3) := by decide +kernel
theorem test2C4 : Check 19 6 1 6 [] x2 x3 (4 : D 3) := by decide +kernel
theorem test2C5 : Check 19 6 1 6 [] x2 x3 (5 : D 3) := by decide +kernel
theorem test2Bound : Bound (k := 3) 1 6 [] (level 19 x2) (level 19 x3) := by
  apply check_sound (p := 6) (by decide) test2Guard
  intro c; fin_cases c
  · exact test2C0
  · exact test2C1
  · exact test2C2
  · exact test2C3
  · exact test2C4
  · exact test2C5
end Anchor37
end Rainbow
