import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Divisibility by nine alone is not an inductive invariant of the divisor-sum map.
example : ¬ (∀ m : ℕ, 9 ∣ m → 9 ∣ ArithmeticFunction.sigma 1 m) := by
  intro h
  have h9 : ¬ 9 ∣ ArithmeticFunction.sigma 1 9 := by decide
  exact h9 (h 9 (dvd_refl 9))

-- Requiring evenness as well does not give the missing invariant.
example : ¬ (∀ m : ℕ, 18 ∣ m → 9 ∣ ArithmeticFunction.sigma 1 m) := by
  intro h
  have h18 : ¬ 9 ∣ ArithmeticFunction.sigma 1 18 := by decide
  exact h18 (h 18 (dvd_refl 18))
