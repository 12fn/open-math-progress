import Anchor37Data
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Anchor37
theorem test3Guard : Guard 3 19 6 x3 := by decide +kernel
theorem test3C0 : Check 19 6 1 6 [] x3 x4 (0 : D 3) := by decide +kernel
theorem test3C1 : Check 19 6 1 6 [] x3 x4 (1 : D 3) := by decide +kernel
theorem test3C2 : Check 19 6 1 6 [] x3 x4 (2 : D 3) := by decide +kernel
theorem test3C3 : Check 19 6 1 6 [] x3 x4 (3 : D 3) := by decide +kernel
theorem test3C4 : Check 19 6 1 6 [] x3 x4 (4 : D 3) := by decide +kernel
theorem test3C5 : Check 19 6 1 6 [] x3 x4 (5 : D 3) := by decide +kernel
theorem test3Bound : Bound (k := 3) 1 6 [] (level 19 x3) (level 19 x4) := by
  apply check_sound (p := 6) (by decide) test3Guard
  intro c; fin_cases c
  · exact test3C0
  · exact test3C1
  · exact test3C2
  · exact test3C3
  · exact test3C4
  · exact test3C5
theorem test4Guard : Guard 3 19 6 x4 := by decide +kernel
theorem test4C0 : Check 19 6 1 6 [] x4 x5 (0 : D 3) := by decide +kernel
theorem test4C1 : Check 19 6 1 6 [] x4 x5 (1 : D 3) := by decide +kernel
theorem test4C2 : Check 19 6 1 6 [] x4 x5 (2 : D 3) := by decide +kernel
theorem test4C3 : Check 19 6 1 6 [] x4 x5 (3 : D 3) := by decide +kernel
theorem test4C4 : Check 19 6 1 6 [] x4 x5 (4 : D 3) := by decide +kernel
theorem test4C5 : Check 19 6 1 6 [] x4 x5 (5 : D 3) := by decide +kernel
theorem test4Bound : Bound (k := 3) 1 6 [] (level 19 x4) (level 19 x5) := by
  apply check_sound (p := 6) (by decide) test4Guard
  intro c; fin_cases c
  · exact test4C0
  · exact test4C1
  · exact test4C2
  · exact test4C3
  · exact test4C4
  · exact test4C5
theorem test5Guard : Guard 3 19 6 x5 := by decide +kernel
theorem test5C0 : Check 19 6 1 6 [] x5 x6 (0 : D 3) := by decide +kernel
theorem test5C1 : Check 19 6 1 6 [] x5 x6 (1 : D 3) := by decide +kernel
theorem test5C2 : Check 19 6 1 6 [] x5 x6 (2 : D 3) := by decide +kernel
theorem test5C3 : Check 19 6 1 6 [] x5 x6 (3 : D 3) := by decide +kernel
theorem test5C4 : Check 19 6 1 6 [] x5 x6 (4 : D 3) := by decide +kernel
theorem test5C5 : Check 19 6 1 6 [] x5 x6 (5 : D 3) := by decide +kernel
theorem test5Bound : Bound (k := 3) 1 6 [] (level 19 x5) (level 19 x6) := by
  apply check_sound (p := 6) (by decide) test5Guard
  intro c; fin_cases c
  · exact test5C0
  · exact test5C1
  · exact test5C2
  · exact test5C3
  · exact test5C4
  · exact test5C5
end Anchor37
end Rainbow
