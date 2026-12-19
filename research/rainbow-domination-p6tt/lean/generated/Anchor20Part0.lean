import Anchor20Data
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Anchor20
theorem test0Guard : Guard 2 100 51 x0 := by decide +kernel
theorem test0C0 : Check 100 51 4 21 [] x0 x1 (0 : D 2) := by decide +kernel
theorem test0C1 : Check 100 51 4 21 [] x0 x1 (1 : D 2) := by decide +kernel
theorem test0C2 : Check 100 51 4 21 [] x0 x1 (2 : D 2) := by decide +kernel
theorem test0C3 : Check 100 51 4 21 [] x0 x1 (3 : D 2) := by decide +kernel
theorem test0C4 : Check 100 51 4 21 [] x0 x1 (4 : D 2) := by decide +kernel
theorem test0Bound : Bound (k := 2) 4 21 [] (level 100 x0) (level 100 x1) := by
  apply check_sound (p := 51) (by decide) test0Guard
  intro c; fin_cases c
  · exact test0C0
  · exact test0C1
  · exact test0C2
  · exact test0C3
  · exact test0C4
theorem test1Guard : Guard 2 100 51 x1 := by decide +kernel
theorem test1C0 : Check 100 51 4 21 [] x1 x2 (0 : D 2) := by decide +kernel
theorem test1C1 : Check 100 51 4 21 [] x1 x2 (1 : D 2) := by decide +kernel
theorem test1C2 : Check 100 51 4 21 [] x1 x2 (2 : D 2) := by decide +kernel
theorem test1C3 : Check 100 51 4 21 [] x1 x2 (3 : D 2) := by decide +kernel
theorem test1C4 : Check 100 51 4 21 [] x1 x2 (4 : D 2) := by decide +kernel
theorem test1Bound : Bound (k := 2) 4 21 [] (level 100 x1) (level 100 x2) := by
  apply check_sound (p := 51) (by decide) test1Guard
  intro c; fin_cases c
  · exact test1C0
  · exact test1C1
  · exact test1C2
  · exact test1C3
  · exact test1C4
theorem test2Guard : Guard 2 100 51 x2 := by decide +kernel
theorem test2C0 : Check 100 51 4 21 [] x2 x3 (0 : D 2) := by decide +kernel
theorem test2C1 : Check 100 51 4 21 [] x2 x3 (1 : D 2) := by decide +kernel
theorem test2C2 : Check 100 51 4 21 [] x2 x3 (2 : D 2) := by decide +kernel
theorem test2C3 : Check 100 51 4 21 [] x2 x3 (3 : D 2) := by decide +kernel
theorem test2C4 : Check 100 51 4 21 [] x2 x3 (4 : D 2) := by decide +kernel
theorem test2Bound : Bound (k := 2) 4 21 [] (level 100 x2) (level 100 x3) := by
  apply check_sound (p := 51) (by decide) test2Guard
  intro c; fin_cases c
  · exact test2C0
  · exact test2C1
  · exact test2C2
  · exact test2C3
  · exact test2C4
theorem test3Guard : Guard 2 100 51 x3 := by decide +kernel
theorem test3C0 : Check 100 51 4 21 [] x3 x4 (0 : D 2) := by decide +kernel
theorem test3C1 : Check 100 51 4 21 [] x3 x4 (1 : D 2) := by decide +kernel
theorem test3C2 : Check 100 51 4 21 [] x3 x4 (2 : D 2) := by decide +kernel
theorem test3C3 : Check 100 51 4 21 [] x3 x4 (3 : D 2) := by decide +kernel
theorem test3C4 : Check 100 51 4 21 [] x3 x4 (4 : D 2) := by decide +kernel
theorem test3Bound : Bound (k := 2) 4 21 [] (level 100 x3) (level 100 x4) := by
  apply check_sound (p := 51) (by decide) test3Guard
  intro c; fin_cases c
  · exact test3C0
  · exact test3C1
  · exact test3C2
  · exact test3C3
  · exact test3C4
end Anchor20
end Rainbow
