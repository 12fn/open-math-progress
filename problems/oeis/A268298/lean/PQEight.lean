import PQFinish
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
lemma pq_eight : ¬(7:ℤ)^8 ∣ interior 7 6 3 11 := by
  rw [inner_prime_sum (by decide : Nat.Prime 11)]
  simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short]
  decide +kernel
