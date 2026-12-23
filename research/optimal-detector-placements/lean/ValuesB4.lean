import Model

open Finset

namespace DetectorPlacement

/-! Exact values, one kernel computation per representative. -/

lemma ltB17 : ival 8 16 23 1 ![0, 0, 0, 0, 1, 2, 3, 4, 5] < 10884023844864 := by decide +kernel
lemma ltB18 : ival 8 16 23 1 ![0, 0, 0, 1, 1, 1, 2, 2, 2] < 10884023844864 := by decide +kernel
lemma ltB19 : ival 8 16 23 1 ![0, 0, 0, 1, 1, 1, 2, 2, 3] < 10884023844864 := by decide +kernel
lemma ltB20 : ival 8 16 23 1 ![0, 0, 0, 1, 1, 1, 2, 3, 4] < 10884023844864 := by decide +kernel
lemma ltB21 : ival 8 16 23 1 ![0, 0, 0, 1, 1, 2, 2, 3, 3] < 10884023844864 := by decide +kernel
lemma ltB22 : ival 8 16 23 1 ![0, 0, 0, 1, 1, 2, 2, 3, 4] < 10884023844864 := by decide +kernel

end DetectorPlacement
