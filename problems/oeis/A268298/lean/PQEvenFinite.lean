import PQEvenAdj
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma pq_even_finite : ∀ j : Fin 18, 5 ≤ j.val → j.val.Prime →
    ∀ i : Fin 103, j.val < i.val → i.val < j.val^2 → i.val < 6*j.val → j.val^2 < 8*i.val →
      (j.val ∣ i.val-4 ∨ j.val ∣ i.val+1) → i.val.Prime →
      (i.val=11 ∧ j.val=7) ∨
      ¬(j.val:ℤ)^4 ∣ inner j.val 2 (3*i.val) 1 + inner j.val 2 3 i.val := by
  simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short]
  decide +kernel
