import Mathlib

-- A prime polynomial value outside the Sophie Germain subcase.
example : Nat.Prime (2 * 18 ^ 2 + 50 * 18 + 23) := by norm_num
example : 2 * (2 * 18 ^ 2 + 50 * 18 + 23) + 1 = 7 * 449 := by norm_num
example : ¬ Nat.Prime (2 * (2 * 18 ^ 2 + 50 * 18 + 23) + 1) := by norm_num
