import Mathlib
namespace OMA.S_oeis_a261303

/-- The sequence A261303: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (3 * n + 2)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (3 * n + 2) : ℤ))
end OMA.S_oeis_a261303
