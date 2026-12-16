import PQOddLead
open Finset OMA.S_oeis_a268298
namespace A268298

def pqOddExceptions (p q : ℕ) : Prop :=
  (p=19 ∧ q=7) ∨ (p=31 ∧ q=7) ∨ (p=23 ∧ q=11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
lemma pq_odd_finite : ∀ j : Fin 29, 5 ≤ j.val → j.val.Prime →
    ∀ i : Fin 225, j.val < i.val → i.val < j.val^2 → i.val < 8*j.val →
    (j.val^2 ≤ 6*i.val ∨ 3*j.val< i.val) → i.val.Prime → pqOddTest i.val j.val →
      pqOddExceptions i.val j.val ∨ (19 ≤ j.val ∧
        (6*j.val ≤ i.val ∨ (3*i.val+2 ≤ j.val^2 ∧ 3*j.val< i.val ∧ 20*i.val<107*j.val))) := by
  simp only [pqOddTest,pqOddExceptions,inner,sum_range_succ,sum_range_zero,G,B,F,choose_short,ite_prop_iff_or]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
lemma pq_odd_five {p q : ℕ} (hp : p.Prime) (h : pqOddExceptions p q) :
    avoids q 2 p ∧ avoids q 2 (3*p) ∧ ¬(q:ℤ)^5 ∣ interior q 3 3 p := by
  rw [inner_prime_sum hp]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [avoids,inner,sum_range_succ,sum_range_zero,G,B,F,choose_short] <;> decide +kernel
