import Model

open Finset

namespace DetectorPlacement

/-! Exact values, one kernel computation per representative. -/

lemma ltA11 : ival 5 19 8 16 ![0, 0, 0, 0, 0, 1, 2, 3, 4] < 4151433454659 := by decide +kernel
lemma ltA12 : ival 5 19 8 16 ![0, 0, 0, 0, 1, 1, 1, 1, 2] < 4151433454659 := by decide +kernel
lemma ltA13 : ival 5 19 8 16 ![0, 0, 0, 0, 1, 1, 1, 2, 2] < 4151433454659 := by decide +kernel
lemma ltA14 : ival 5 19 8 16 ![0, 0, 0, 0, 1, 1, 1, 2, 3] < 4151433454659 := by decide +kernel
lemma ltA15 : ival 5 19 8 16 ![0, 0, 0, 0, 1, 1, 2, 2, 3] < 4151433454659 := by decide +kernel
lemma ltA16 : ival 5 19 8 16 ![0, 0, 0, 0, 1, 1, 2, 3, 4] < 4151433454659 := by decide +kernel

end DetectorPlacement
