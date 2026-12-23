import Model

open Finset

namespace DetectorPlacement

/-! Exact values, one kernel computation per representative. -/

lemma ltA17 : ival 5 19 8 16 ![0, 0, 0, 0, 1, 2, 3, 4, 5] < 4151433454659 := by decide +kernel
lemma ltA18 : ival 5 19 8 16 ![0, 0, 0, 1, 1, 1, 2, 2, 2] < 4151433454659 := by decide +kernel
lemma ltA19 : ival 5 19 8 16 ![0, 0, 0, 1, 1, 1, 2, 2, 3] < 4151433454659 := by decide +kernel
lemma ltA20 : ival 5 19 8 16 ![0, 0, 0, 1, 1, 1, 2, 3, 4] < 4151433454659 := by decide +kernel
lemma ltA21 : ival 5 19 8 16 ![0, 0, 0, 1, 1, 2, 2, 3, 3] < 4151433454659 := by decide +kernel
lemma ltA22 : ival 5 19 8 16 ![0, 0, 0, 1, 1, 2, 2, 3, 4] < 4151433454659 := by decide +kernel

end DetectorPlacement
