namespace OMA.S_oeis_a258778

/-- `p` is an absolute prime in base `b`: every permutation of its base-`b` digits has a prime value. -/
def IsAbsPrime (b p : ℕ) : Prop :=
  ∀ l ∈ (Nat.digits b p).permutations, Nat.Prime (Nat.ofDigits b l)

/-- The n-th prime, with n starting at 1. -/
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A258778: least base b ≥ 2 such that prime(n) is an absolute prime in base b. -/
noncomputable def a (n : ℕ) : ℕ := sInf {b : ℕ | 2 ≤ b ∧ IsAbsPrime b (pr n)}

end OMA.S_oeis_a258778

namespace A258802
open OMA.S_oeis_a258778 OMA.S_oeis_a258802

theorem exact_implication
    (h : ∀ p : ℕ, p.Prime → ((∃ b : ℕ, GoodBase p b) ↔ 5 ≤ p)) :
    ∀ n : ℕ, 2 < n → a n < pr n - 1 :=
  implies_A258778 h

theorem factor_cycle :
    Nat.Prime 193 ∧ 5*(5+1) ≤ 193 ∧ 7*(7+1) ≤ 193 ∧
    (5 + 193/5 * (193%5) : ℕ) = 119 ∧
    (7 + 193/7 * (193%7) : ℕ) = 115 ∧
    Nat.minFac 119 = 7 ∧ Nat.minFac 115 = 5 ∧
    ¬Nat.Prime 119 ∧ ¬Nat.Prime 115 := by decide +kernel
end A258802
