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

namespace Obstruction
open scoped NumberTheorySymbols
open ZMod

lemma inert {p : ℕ} (h : p % 20 = 11) : ¬IsSquare (-5 : ZMod p) := by
  suffices s : J(-(5 : ℤ) | p) = -1 by
    simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one s
  have hp : Odd p := Nat.odd_iff.mpr (by omega)
  have h5 : J((p : ℤ) | 5) = J(1 | 5) := by
    apply jacobiSym.mod_left'
    omega
  have he := jacobiSym.quadratic_reciprocity_one_mod_four
    (show 5 % 4 = 1 by decide) hp
  norm_num at he
  rw [jacobiSym.neg _ hp, χ₄_nat_three_mod_four (by omega), he, h5, jacobiSym.one_left]
  norm_num

lemma inert_dvd {p u w : ℕ} (hp : p.Prime) (h : p % 20 = 11)
    (e : p ∣ u^2+5*w^2) : p^2 ∣ u^2+5*w^2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr e
  push_cast at hz
  have hw : (w : ZMod p) = 0 := by
    by_contra hne
    apply inert h
    refine ⟨(u:ZMod p)/w, ?_⟩
    field_simp
    linear_combination -hz
  have hu : (u : ZMod p) = 0 := by simpa [hw] using hz
  apply dvd_add
  · exact pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp hu) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp hw) _) _
