import Certificate
import Mathlib.Tactic.NormNum

namespace A211384Partial
open OMA.S_oeis_a211384

/-- If either index is odd with all prime factors in {3,5}, the stated
classification of unit increments at composite indices holds. -/
theorem unit_around_three_five (i j n : ℕ)
    (hidx : n = 3^i * 5^j ∨ n = 3^i * 5^j + 1) (hn : 1 < n) (hc : ¬ n.Prime) :
    a n = a (n - 1) + 1 ↔ n = 10 ∨ n = 25 := by
  by_cases hbound : n ≤ 1126
  · exact checked_prefix hbound hn hc
  have large : 3 ≤ i ∨ 4 ≤ j := by
    by_contra! h
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) (show i ≤ 2 by omega)
    have h5 := Nat.pow_le_pow_right (by decide : 0 < 5) (show j ≤ 3 by omega)
    have hle := Nat.mul_le_mul h3 h5
    norm_num at hle
    omega
  have odd : (3^i * 5^j) % 2 = 1 := by simp [Nat.mul_mod, Nat.pow_mod]
  have excluded : a (3^i*5^j) ≠ a (3^i*5^j - 1) + 1 ∧
      a (3^i*5^j + 1) ≠ a (3^i*5^j) + 1 := by
    rcases large with hi | hj
    · apply no_unit_around_odd_multiple (d := 27) odd
      · exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hi) _
      · decide +kernel
    · apply no_unit_around_odd_multiple (d := 625) odd
      · exact dvd_mul_of_dvd_right (pow_dvd_pow 5 hj) _
      · exact three_at_625
  rcases hidx with rfl | rfl <;> simp_all <;> omega

end A211384Partial
