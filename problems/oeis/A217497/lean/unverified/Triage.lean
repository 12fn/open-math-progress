import Mathlib

namespace A217497Triage

def f (n : ℕ) : ℕ := 2 * n ^ 2 + 54 * n + 25

example (n : ℕ) : 2 * f n + 679 = (2 * n + 27) ^ 2 := by
  unfold f
  ring

example : f 6 = 421 ∧ (f 6).Prime := by
  norm_num [f]

example (n : ℕ) : f n % 4 = 1 := by
  have h : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hn : n % 4 <;>
    norm_num [f, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hn]

end A217497Triage
