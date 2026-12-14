import Long133
open Finset OMA.S_oeis_a268298
namespace A268298

def longW141 : ℕ := 33312720618553145840562713089120360606823375590405920630576000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma long_factor_141 : ∀ l : Fin 141, 0 < l.val → l.val ∣ longW141 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
lemma long_test_141 : ∀ x : Fin 9, x.val%3=2 →
    longValue (3^(4+2)) x.val longW141 141 % 3^(4+2) ≠ 0 := by
  decide +kernel
#print axioms long_test_141
