import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A066023Investigation

lemma finite_no_interior : ∀ n : Fin 11, ∀ m : Fin (n.val^3),
    1 < n.val → n.val < m.val → ¬ n.val^7+1 ∣ m.val^7+1 := by
  decide +kernel

lemma checked_no_interior {n m : ℕ} (hn : n ≤ 10)
    (hn1 : 1 < n) (hm : n < m) (hmc : m < n^3) : ¬ n^7+1 ∣ m^7+1 := by
  exact finite_no_interior ⟨n,by omega⟩ ⟨m,hmc⟩ hn1 hm

lemma mixed_root_example : 4^7+1 ∣ (564:ℕ)^7+1 := by norm_num
lemma smaller_exponent_counterexample : 6^5+1 ∣ (118:ℕ)^5+1 ∧ 6<118 ∧ 118<6^3 := by norm_num
end A066023Investigation
#print axioms A066023Investigation.finite_no_interior
