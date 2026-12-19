import Anchor21Data
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Anchor21
theorem test4Guard : Guard 2 100 51 x4 := by decide +kernel
theorem test4C0 : Check 100 51 4 21 [] x4 x5 (0 : D 2) := by decide +kernel
theorem test4C1 : Check 100 51 4 21 [] x4 x5 (1 : D 2) := by decide +kernel
theorem test4C2 : Check 100 51 4 21 [] x4 x5 (2 : D 2) := by decide +kernel
theorem test4C3 : Check 100 51 4 21 [] x4 x5 (3 : D 2) := by decide +kernel
theorem test4C4 : Check 100 51 4 21 [] x4 x5 (4 : D 2) := by decide +kernel
theorem test4Bound : Bound (k := 2) 4 21 [] (level 100 x4) (level 100 x5) := by
  apply check_sound (p := 51) (by decide) test4Guard
  intro c; fin_cases c
  · exact test4C0
  · exact test4C1
  · exact test4C2
  · exact test4C3
  · exact test4C4
theorem test5Guard : Guard 2 100 51 x5 := by decide +kernel
theorem test5C0 : Check 100 51 4 21 [] x5 x6 (0 : D 2) := by decide +kernel
theorem test5C1 : Check 100 51 4 21 [] x5 x6 (1 : D 2) := by decide +kernel
theorem test5C2 : Check 100 51 4 21 [] x5 x6 (2 : D 2) := by decide +kernel
theorem test5C3 : Check 100 51 4 21 [] x5 x6 (3 : D 2) := by decide +kernel
theorem test5C4 : Check 100 51 4 21 [] x5 x6 (4 : D 2) := by decide +kernel
theorem test5Bound : Bound (k := 2) 4 21 [] (level 100 x5) (level 100 x6) := by
  apply check_sound (p := 51) (by decide) test5Guard
  intro c; fin_cases c
  · exact test5C0
  · exact test5C1
  · exact test5C2
  · exact test5C3
  · exact test5C4
theorem test6Guard : Guard 2 100 51 x6 := by decide +kernel
theorem test6C0 : Check 100 51 4 21 [] x6 x7 (0 : D 2) := by decide +kernel
theorem test6C1 : Check 100 51 4 21 [] x6 x7 (1 : D 2) := by decide +kernel
theorem test6C2 : Check 100 51 4 21 [] x6 x7 (2 : D 2) := by decide +kernel
theorem test6C3 : Check 100 51 4 21 [] x6 x7 (3 : D 2) := by decide +kernel
theorem test6C4 : Check 100 51 4 21 [] x6 x7 (4 : D 2) := by decide +kernel
theorem test6Bound : Bound (k := 2) 4 21 [] (level 100 x6) (level 100 x7) := by
  apply check_sound (p := 51) (by decide) test6Guard
  intro c; fin_cases c
  · exact test6C0
  · exact test6C1
  · exact test6C2
  · exact test6C3
  · exact test6C4
theorem test7Guard : Guard 2 100 51 x7 := by decide +kernel
theorem test7C0 : Check 100 51 4 21 [] x7 x0 (0 : D 2) := by decide +kernel
theorem test7C1 : Check 100 51 4 21 [] x7 x0 (1 : D 2) := by decide +kernel
theorem test7C2 : Check 100 51 4 21 [] x7 x0 (2 : D 2) := by decide +kernel
theorem test7C3 : Check 100 51 4 21 [] x7 x0 (3 : D 2) := by decide +kernel
theorem test7C4 : Check 100 51 4 21 [] x7 x0 (4 : D 2) := by decide +kernel
theorem test7Bound : Bound (k := 2) 4 21 [] (level 100 x7) (level 100 x0) := by
  apply check_sound (p := 51) (by decide) test7Guard
  intro c; fin_cases c
  · exact test7C0
  · exact test7C1
  · exact test7C2
  · exact test7C3
  · exact test7C4
end Anchor21
end Rainbow
