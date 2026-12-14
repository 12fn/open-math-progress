import R6f
open OMA.S_oeis_a262954
namespace A262954
namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}


theorem encoded (w U X Y Z H : ℕ) : ∃ K, U ≤ K ∧
    total w X Y Z H = encode w K (fun n => (hits X Y Z H n).card) := by
  let S := (univ : Finset (Box X Y Z H))
  let K := S.sup position + 1 + U
  have hl : ∀ p ∈ S, position p ∈ range K := by
    intro p hp
    have hh : position p ≤ S.sup position := le_sup (f := position) hp
    rw [mem_range]
    unfold K; omega
  refine ⟨K,by unfold K;omega,?_⟩
  rw [as_sum,encode,← sum_fiberwise_of_maps_to hl (fun p => (2^w)^position p)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem certified (hw : 2 ≤ w) (hc : X*Y ≤ marker w)
    (hb : checkBits w L U (total w X Y Z H)) (hl : L ≤ n) (hu : n < U) : GoalAt n := by
  obtain ⟨K,hK,ht⟩ := encoded w U X Y Z H
  rw [ht] at hb
  exact enough (at_least hw hl hu hK (fun i => (hits_le X Y Z H i).trans hc) hb)

end Pack


end A262954
