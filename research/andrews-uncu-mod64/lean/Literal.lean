import Mathlib.Data.Nat.Prime.Basic

namespace Literal

/-- Count in descending order, with even parts only once the first even
    part has been taken. Fuel covers decreases in either sum or cap. -/
def count : ℕ → ℕ → ℕ → Bool → ℕ
  | 0, n, _, _ => if n == 0 then 1 else 0
  | t+1, n, c, evenOnly =>
    if n == 0 then 1 else if c == 0 then 0 else
    count t n (c-1) evenOnly +
      if c > n then 0 else if c % 2 == 0 then count t (n-c) (c-1) true
      else if evenOnly then 0 else count t (n-c) c false

def L (n : ℕ) := count (2*n) n n false

set_option maxRecDepth 4000
theorem counts : L 0 = 1 ∧ L 12 = 21 ∧ L 20 = 87 ∧ L 22 = 118 ∧ L 42 = 1768 := by
  decide +kernel

theorem counterexamples :
    Nat.Prime 7 ∧ Nat.Prime 11 ∧
    L (2 * 11 + (11^2-1)/6) % 16 ≠ 0 ∧
    L (2 * 7 + (7^2-1)/6) % 64 ≠ 0 ∧
    L ((11^2-1)/6) % 64 ≠ ((11^2+3*11+3)*L 0) % 64 := by
  decide +kernel

#print axioms counts
#print axioms counterexamples
end Literal
