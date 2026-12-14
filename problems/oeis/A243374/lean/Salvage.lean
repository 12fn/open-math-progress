import Mathlib

/-- The decimal concatenation a//b (copy of the statement's helper). -/
def cat (a b : ℕ) : ℕ := a * 10 ^ (Nat.digits 10 b).length + b

/-- The two concatenations are tied by one linear relation: with `L`, `m` the digit counts of
`n`, `k`, we have `k//n + n * (10^(L+m) - 1) = 10^L * (n//k)`. So the target asks for primes
`p = n//k` and `q = 10^L * p - n * (10^(L+m) - 1)`: a binary problem `10^L * p - q = c`. -/
theorem cat_swap (n k : ℕ) :
    cat k n + n * (10 ^ ((Nat.digits 10 n).length + (Nat.digits 10 k).length) - 1)
      = 10 ^ (Nat.digits 10 n).length * cat n k := by
  unfold cat
  have h : 1 ≤ 10 ^ ((Nat.digits 10 n).length + (Nat.digits 10 k).length) := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
  rw [hc, Nat.add_sub_cancel_left]
  have : 10 ^ (Nat.digits 10 n).length * 10 ^ (Nat.digits 10 k).length = 1 + c := by
    rw [← pow_add, hc]
  nlinarith [this]

/-- Necessity of the last-digit condition (the easy, known direction): if `n//k` and `k//n` are
both prime with `k > 0` then `n` is coprime to 10 or the pair is degenerate; here only the
even case is recorded: `k//n` prime and `n` even forces `k//n = 2`. -/
theorem cat_even (n k : ℕ) (hn : 0 < n) (h2 : 2 ∣ n) (hp : (cat k n).Prime) : cat k n = 2 := by
  have hL : (Nat.digits 10 n).length ≠ 0 := by
    simp [Nat.digits_eq_nil_iff_eq_zero]; omega
  have : 2 ∣ cat k n := by
    unfold cat
    exact dvd_add (Dvd.dvd.mul_left (dvd_pow (by norm_num) hL) _) h2
  exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 this).symm

#print axioms cat_swap
#print axioms cat_even
