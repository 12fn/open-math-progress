import Mathlib

/-!
# A282161: Number of ways to write n as x^2 + y^2 + z^2 + w^2 with x and (12*x)^2 + (5*y-10*z)^2 both squares, where x,y,z are nonnegative integers and w is a positive integer.

Source: https://oeis.org/A282161
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A282161 (Zhi-Wei Sun, Feb 07 2017), part (i): a(n) > 0
for all n > 0, and a(n) = 1 only for n = 16^k*m (k = 0,1,2,... and m = 1, 23, 28, 79, 119, 191,
223, 263, 463, 703, 860, 1052).

Conventions:
* The sequence has offset 1 (data 1, 3, 2, 2, 5, 4, 2, 2, 4, 6, 4, 3, ...). `a n` is the number of
  quadruples (x, y, z, w) of natural numbers with w > 0, both x and (12*x)^2 + (5*y-10*z)^2
  squares, and n = x^2 + y^2 + z^2 + w^2, exactly as in the OEIS name.
* `a square` means the square of an integer (0 included), which is Mathlib's `IsSquare`.
* The quantity (12*x)^2 + (5*y-10*z)^2 is computed in `ℤ`, since 5*y - 10*z may be negative.
* Only part (i) of the conjecture is formalized; part (ii) concerns another form.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a282161

/-- The condition in the name of A282161 on a tuple, for a given n. -/
def P (n : ℕ) (x y z w : ℕ) : Prop :=
  0 < w ∧ IsSquare x ∧ IsSquare ((12 * (x : ℤ)) ^ 2 + (5 * (y : ℤ) - 10 * (z : ℤ)) ^ 2) ∧
  x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- A282161: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

end OMA.S_oeis_a282161
#check Int.prime_two
#check Int.prime_iff_natAbs_prime
#check Prime.dvd_of_dvd_pow
#check Set.ncard_congr
#check Set.ncard_congr'
#check Set.ncard_image_of_injective
#check Nat.ModEq.of_dvd
#check Nat.ModEq.add_left
#check Nat.ModEq.mul_left
#check Nat.ModEq.cancel_left_of_coprime
#check Nat.coprime_comm
#check Nat.ModEq.eq_zero_of_dvd
#check Nat.ModEq.dvd_iff
#check Nat.modEq_zero_iff_dvd
#check Nat.coprime_of_lt_prime
#check Nat.Coprime.pow_right
#check Nat.Coprime.pow_left
#check Nat.modEq_iff_dvd'
#check Int.natAbs_sq
#check Int.natAbs_mul_self
#check Nat.sq_divisible_by_four
#check Nat.mul_self_inj
#check Nat.dvd_of_mod_eq_zero
#check Nat.ModEq.add_fac
#check Nat.ModEq.add_left_cancel
#check Nat.ModEq.add_right_cancel
