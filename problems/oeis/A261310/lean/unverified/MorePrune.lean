import Sparse
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
def moreChoices : List ℕ := ([1,3,9,27,81] : List ℕ).flatMap fun x =>
  ([1,7,49] : List ℕ).flatMap fun y => ([1,11,121] : List ℕ).flatMap fun z =>
    ([1,13,169] : List ℕ).map fun w => x*y*z*w
def moreAlpha := moreChoices.filter fun r => 1 < r

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 4096 in
theorem more_short : prune moreAlpha 13 [] = true := by decide +kernel

end ZeroSpacing
