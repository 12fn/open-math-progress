import Mathlib

namespace OMA.S_oeis_a113604

def f (k : ℕ) : ℕ := k + (Nat.digits 10 k).sum

def vanishes (n : ℕ) : Prop := ∀ k : ℕ, ¬ (f^[k] n).Prime

end OMA.S_oeis_a113604

open OMA.S_oeis_a113604

example :
    (∀ n : ℕ, 1 ≤ n → vanishes n → 3 ∣ n) ↔
    (∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ n → ∃ k : ℕ, (f^[k] n).Prime) := by
  classical
  constructor
  · intro h n hn h3
    by_contra hp
    have hv : vanishes n := by
      intro k hk
      exact hp ⟨k, hk⟩
    exact h3 (h n hn hv)
  · intro h n hn hv
    by_contra h3
    obtain ⟨k, hk⟩ := h n hn h3
    exact hv k hk

example (n : ℕ) : 3 ∣ f n ↔ 3 ∣ n := by
  have hd := Nat.modEq_three_digits_sum n
  change n % 3 = (Nat.digits 10 n).sum % 3 at hd
  change (n + (Nat.digits 10 n).sum) % 3 = 0 ↔ n % 3 = 0
  rw [Nat.add_mod]
  omega
