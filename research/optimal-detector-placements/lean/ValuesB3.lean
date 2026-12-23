import Model

open Finset

namespace DetectorPlacement

/-! Exact values, one kernel computation per representative. -/

lemma ltB11 : ival 8 16 23 1 ![0, 0, 0, 0, 0, 1, 2, 3, 4] < 10884023844864 := by decide +kernel
lemma ltB12 : ival 8 16 23 1 ![0, 0, 0, 0, 1, 1, 1, 1, 2] < 10884023844864 := by decide +kernel
lemma ltB13 : ival 8 16 23 1 ![0, 0, 0, 0, 1, 1, 1, 2, 2] < 10884023844864 := by decide +kernel
lemma ltB14 : ival 8 16 23 1 ![0, 0, 0, 0, 1, 1, 1, 2, 3] < 10884023844864 := by decide +kernel
lemma ltB15 : ival 8 16 23 1 ![0, 0, 0, 0, 1, 1, 2, 2, 3] < 10884023844864 := by decide +kernel
lemma ltB16 : ival 8 16 23 1 ![0, 0, 0, 0, 1, 1, 2, 3, 4] < 10884023844864 := by decide +kernel

end DetectorPlacement
