import BlockCheck
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 18000 in
lemma big_factor : ∀ i : Fin 3591, 0 < i.val → i.val ∣ hugeW := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma big_test_mid : ∀ i : Fin 81, i.val%9=5 → i.val%27 ≠ 14 →
    bigValue (3^11) i.val % 3^11 ≠ 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma big_test_last : ∀ i : Fin 243, i.val%27=14 →
    bigValue (3^12) i.val % 3^12 ≠ 0 := by decide +kernel
#print axioms big_test_mid
#print axioms big_test_last
