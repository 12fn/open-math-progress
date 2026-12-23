import Model

open Finset

namespace DetectorPlacement

/-! Exact values, one kernel computation per representative. -/

lemma ltA5 : ival 5 19 8 16 ![0, 0, 0, 0, 0, 0, 1, 1, 2] < 4151433454659 := by decide +kernel
lemma ltA6 : ival 5 19 8 16 ![0, 0, 0, 0, 0, 0, 1, 2, 3] < 4151433454659 := by decide +kernel
lemma ltA7 : ival 5 19 8 16 ![0, 0, 0, 0, 0, 1, 1, 1, 1] < 4151433454659 := by decide +kernel
lemma ltA8 : ival 5 19 8 16 ![0, 0, 0, 0, 0, 1, 1, 1, 2] < 4151433454659 := by decide +kernel
lemma ltA9 : ival 5 19 8 16 ![0, 0, 0, 0, 0, 1, 1, 2, 2] < 4151433454659 := by decide +kernel
lemma ltA10 : ival 5 19 8 16 ![0, 0, 0, 0, 0, 1, 1, 2, 3] < 4151433454659 := by decide +kernel

end DetectorPlacement
