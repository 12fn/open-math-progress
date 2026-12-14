import StrideOff
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
lemma small_17_test : ∀ i : Fin 256, let p := i.val
    5 ≤ p → p%2=1 → p%3=2 → ∀ j : Fin 90, let t := 3^j.val
    2*p^17<3*t → t<p^17 → ¬(p ∣ t+t/p ∨ p^8 ∣ t-1) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 9000000 in
lemma small_47_test : ∀ i : Fin 256, let p := i.val
    5 ≤ p → p%2=1 → p%3=2 → ∀ j : Fin 240, let t := 3^j.val
    2*p^47<3*t → t<p^47 → ¬(p ∣ t+t/p ∨ p^23 ∣ t-1) := by decide +kernel
#print axioms small_47_test
