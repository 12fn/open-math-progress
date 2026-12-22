import All
import Distance

open DCW

theorem theorem_6_13_rows {v s : ℕ}
    (hv : v ∈ [23,27,31,35,39,45,47,53,55,57,59,61,63,65,67,165,175,191])
    (hs : s%2=1) (lo : v ≤ s) (hi : s ≤ 2*v-1) : BinaryOptimal v s :=
  toBinary (Result.all_rows hv hs lo hi)

theorem odd_upper {v s : ℕ} (odd : v%2=1) (l : List W) (h : BinaryCode v s l) :
    l.length ≤ s*(v-1)/4 := upper odd l (code_iff.mpr h)

#print axioms theorem_6_13_rows
#print axioms odd_upper
