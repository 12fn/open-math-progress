import Anchor32Data
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Anchor32
theorem test6Guard : Guard 3 19 6 x6 := by decide +kernel
theorem test6C0 : Check 19 6 1 6 [] x6 x7 (0 : D 3) := by decide +kernel
theorem test6C1 : Check 19 6 1 6 [] x6 x7 (1 : D 3) := by decide +kernel
theorem test6C2 : Check 19 6 1 6 [] x6 x7 (2 : D 3) := by decide +kernel
theorem test6C3 : Check 19 6 1 6 [] x6 x7 (3 : D 3) := by decide +kernel
theorem test6C4 : Check 19 6 1 6 [] x6 x7 (4 : D 3) := by decide +kernel
theorem test6C5 : Check 19 6 1 6 [] x6 x7 (5 : D 3) := by decide +kernel
theorem test6Bound : Bound (k := 3) 1 6 [] (level 19 x6) (level 19 x7) := by
  apply check_sound (p := 6) (by decide) test6Guard
  intro c; fin_cases c
  · exact test6C0
  · exact test6C1
  · exact test6C2
  · exact test6C3
  · exact test6C4
  · exact test6C5
theorem test7Guard : Guard 3 19 6 x7 := by decide +kernel
theorem test7C0 : Check 19 6 1 6 [] x7 x8 (0 : D 3) := by decide +kernel
theorem test7C1 : Check 19 6 1 6 [] x7 x8 (1 : D 3) := by decide +kernel
theorem test7C2 : Check 19 6 1 6 [] x7 x8 (2 : D 3) := by decide +kernel
theorem test7C3 : Check 19 6 1 6 [] x7 x8 (3 : D 3) := by decide +kernel
theorem test7C4 : Check 19 6 1 6 [] x7 x8 (4 : D 3) := by decide +kernel
theorem test7C5 : Check 19 6 1 6 [] x7 x8 (5 : D 3) := by decide +kernel
theorem test7Bound : Bound (k := 3) 1 6 [] (level 19 x7) (level 19 x8) := by
  apply check_sound (p := 6) (by decide) test7Guard
  intro c; fin_cases c
  · exact test7C0
  · exact test7C1
  · exact test7C2
  · exact test7C3
  · exact test7C4
  · exact test7C5
theorem test8Guard : Guard 3 19 6 x8 := by decide +kernel
theorem test8C0 : Check 19 6 1 6 [] x8 x9 (0 : D 3) := by decide +kernel
theorem test8C1 : Check 19 6 1 6 [] x8 x9 (1 : D 3) := by decide +kernel
theorem test8C2 : Check 19 6 1 6 [] x8 x9 (2 : D 3) := by decide +kernel
theorem test8C3 : Check 19 6 1 6 [] x8 x9 (3 : D 3) := by decide +kernel
theorem test8C4 : Check 19 6 1 6 [] x8 x9 (4 : D 3) := by decide +kernel
theorem test8C5 : Check 19 6 1 6 [] x8 x9 (5 : D 3) := by decide +kernel
theorem test8Bound : Bound (k := 3) 1 6 [] (level 19 x8) (level 19 x9) := by
  apply check_sound (p := 6) (by decide) test8Guard
  intro c; fin_cases c
  · exact test8C0
  · exact test8C1
  · exact test8C2
  · exact test8C3
  · exact test8C4
  · exact test8C5
end Anchor32
end Rainbow
