import PQTest
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
lemma pq_test_odd : ∀ j : Fin 29, 5 ≤ j.val → j.val.Prime →
    ∀ i : Fin 225, j.val < i.val → i.val < j.val^2 → i.val < 8*j.val → i.val.Prime →
      pqTry i.val j.val 3 41 29=true ∧ pqTry i.val j.val 5 41 29=true := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
lemma pq_test_even : ∀ j : Fin 18, 5 ≤ j.val → j.val.Prime →
    ∀ i : Fin 103, j.val < i.val → i.val < j.val^2 → i.val < 6*j.val → j.val^2 < 8*i.val → i.val.Prime →
      pqTry i.val j.val 4 31 17=true ∧ pqTry i.val j.val 6 31 17=true := by
  decide +kernel
