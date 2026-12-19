import Anchor21Part0
import Anchor21Part4
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Anchor21
noncomputable def chart : Fin 8 → State 2 → ℕ := ![level 100 x0, level 100 x1, level 100 x2, level 100 x3, level 100 x4, level 100 x5, level 100 x6, level 100 x7]
theorem result : AtRoot f2 root21 := by
  apply via2 (f := chart)
  · intro r; fin_cases r
    · exact test0Bound
    · exact test1Bound
    · exact test2Bound
    · exact test3Bound
    · exact test4Bound
    · exact test5Bound
    · exact test6Bound
    · exact test7Bound
  · exact level_le root21 (w := 100) (x := x0) (i := 12) (by decide +kernel)
  · intro r; fin_cases r
    · exact low_sound (s := rot root21) (i := due2 0) test0Guard (by decide +kernel)
    · exact low_sound (s := rot root21) (i := due2 1) test1Guard (by decide +kernel)
    · exact low_sound (s := rot root21) (i := due2 2) test2Guard (by decide +kernel)
    · exact low_sound (s := rot root21) (i := due2 3) test3Guard (by decide +kernel)
    · exact low_sound (s := rot root21) (i := due2 4) test4Guard (by decide +kernel)
    · exact low_sound (s := rot root21) (i := due2 5) test5Guard (by decide +kernel)
    · exact low_sound (s := rot root21) (i := due2 6) test6Guard (by decide +kernel)
    · exact low_sound (s := rot root21) (i := due2 7) test7Guard (by decide +kernel)
end Anchor21
end Rainbow
