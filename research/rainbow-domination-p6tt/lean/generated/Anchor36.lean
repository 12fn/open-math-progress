import Anchor36Part0
import Anchor36Part3
import Anchor36Part6
import Anchor36Part9
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Anchor36
noncomputable def chart : Fin 10 → State 3 → ℕ := ![level 19 x0, level 19 x1, level 19 x2, level 19 x3, level 19 x4, level 19 x5, level 19 x6, level 19 x7, level 19 x8, level 19 x9]
theorem result : AtRoot f3 root36 := by
  apply via3 (f := chart)
  · intro r; fin_cases r
    · exact test0Bound
    · exact test1Bound
    · exact test2Bound
    · exact test3Bound
    · exact test4Bound
    · exact test5Bound
    · exact test6Bound
    · exact test7Bound
    · exact test8Bound
    · exact test9Bound
  · exact level_le root36 (w := 19) (x := x0) (i := 0) (by decide +kernel)
  · intro r; fin_cases r
    · exact low_sound (s := rot root36) (i := due3 0) test0Guard (by decide +kernel)
    · exact low_sound (s := rot root36) (i := due3 1) test1Guard (by decide +kernel)
    · exact low_sound (s := rot root36) (i := due3 2) test2Guard (by decide +kernel)
    · exact low_sound (s := rot root36) (i := due3 3) test3Guard (by decide +kernel)
    · exact low_sound (s := rot root36) (i := due3 4) test4Guard (by decide +kernel)
    · exact low_sound (s := rot root36) (i := due3 5) test5Guard (by decide +kernel)
    · exact low_sound (s := rot root36) (i := due3 6) test6Guard (by decide +kernel)
    · exact low_sound (s := rot root36) (i := due3 7) test7Guard (by decide +kernel)
    · exact low_sound (s := rot root36) (i := due3 8) test8Guard (by decide +kernel)
    · exact low_sound (s := rot root36) (i := due3 9) test9Guard (by decide +kernel)
end Anchor36
end Rainbow
