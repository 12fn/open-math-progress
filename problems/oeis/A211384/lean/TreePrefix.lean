import Tree

namespace A211384Partial
open OMA.S_oeis_a211384 ValueTree
private def smallTab := read 11 (compute 11 1126)

private theorem smallTab_spec {i : ℕ} (hi : i ≤ 1126) : smallTab i = a i :=
  compute_spec 11 1126 (by decide) hi

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem tree_prefix {n : ℕ} (h : n ≤ 1126) (h1 : 1 < n) (hc : ¬ n.Prime) :
    a n = a (n-1) + 1 ↔ n = 10 ∨ n = 25 := by
  have test : (List.range 1127).all (fun i => decide (1 < i → ¬ (2 ≤ i ∧ i.minFac = i) →
      (smallTab i = smallTab (i-1) + 1 ↔ i = 10 ∨ i = 25))) = true := by decide +kernel
  rw [← smallTab_spec h, ← smallTab_spec (show n-1 ≤ 1126 by omega)]
  exact (of_decide_eq_true (List.all_eq_true.mp test n (List.mem_range.mpr (by omega)))) h1
    (fun hp => hc (Nat.prime_def_minFac.mpr hp))

end A211384Partial
