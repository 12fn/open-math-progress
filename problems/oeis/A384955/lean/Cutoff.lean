import Growth

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem growing_factorial_ratio (C k s : ℕ) (hk : 0 < k) (hs : 9*k ≤ s)
    (hC : C*(Nat.factorial 9)^k ≤ (9*k).factorial) :
    C^9*(Nat.factorial 9)^s ≤ s.factorial^9 := by
  induction s, hs using Nat.le_induction with
  | base =>
    have h := Nat.pow_le_pow_left hC 9
    rwa [mul_pow, ← pow_mul, Nat.mul_comm k 9] at h
  | succ s hs ih =>
    rw [pow_succ (Nat.factorial 9) s, Nat.factorial_succ s, mul_pow, ← Nat.mul_assoc]
    calc
      _ ≤ s.factorial^9 * (s+1)^9 := Nat.mul_le_mul ih (by
        calc
          Nat.factorial 9 ≤ 10^9 := by decide
          _ ≤ _ := Nat.pow_le_pow_left (by omega) _)
      _ = _ := Nat.mul_comm _ _

theorem magnitude_from_sum {n : ℕ} (hn : a n = n) (k : ℕ) (hk : 0 < k)
    (hs : 9*k ≤ (Nat.digits 10 n).sum) :
    (9*k).factorial/(Nat.factorial 9)^k ≤ n := by
  have h := growing_factorial_ratio _ k _ hk hs (Nat.div_mul_le_self _ _)
  have h' := h.trans (fixed_magnitude hn)
  exact (Nat.pow_le_pow_iff_left (by decide : 9 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_right h' (by positivity))

end OMA.DecimalMultinomial
