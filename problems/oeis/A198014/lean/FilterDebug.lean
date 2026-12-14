import Mathlib
def vtest (a b c d e : ℕ) : Prop := a≤c+d ∧ b≤d+e ∧ c≤e+a ∧ d≤a+b ∧ e≤b+c
instance (a b c d e : ℕ) : Decidable (vtest a b c d e) := by unfold vtest; infer_instance
set_option pp.explicit true in
example (a b c d i : ℕ) : i ∈ (Finset.range a).filter (fun i => vtest (a-1-i) b c (d-1) (i+1)) ↔
    i<a ∧ vtest (a-1-i) b c (d-1) (i+1) := by
  rw [Finset.mem_filter,Finset.mem_range]
