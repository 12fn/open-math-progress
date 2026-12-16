import Long141
open Finset OMA.S_oeis_a268298
namespace A268298

def longW399 : ℕ := 59667938474323557926610970384107539796305717355014061670120366929881205532187367293878763402540062687069192396177530529433679744512785143511161505144900493481243179036448000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma long_factor_399 : ∀ l : Fin 399, 0 < l.val → l.val ∣ longW399 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
lemma long_test_399 : ∀ x : Fin 9, x.val%3=2 →
    longValue (3^(5+2)) x.val longW399 399 % 3^(5+2) ≠ 0 := by
  decide +kernel
#print axioms long_test_399
