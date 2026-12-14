import Mathlib

/-!
# A279612: Number of ways to write n = x^2 + y^2 + z^2 + w^2 with x + 2*y - 2*z a power of 4 (including 4^0 = 1), where x,y,z,w are nonnegative integers.

Source: https://oeis.org/A279612
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A279612 (Zhi-Wei Sun, Dec 15 2016), part (i): a(n) > 0
for all n > 0, and a(n) = 1 only for n = 16^k*q (k = 0,1,2,... and q = 1, 2, 3, 6, 7, 8, 12, 15,
27, 31, 47, 72, 76, 92, 111, 127).

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 2, 3, 1, 1, 1, 3, 5, 2, 1, ...). `a n` is the number of
  quadruples (x, y, z, w) of natural numbers with x + 2*y - 2*z a power of 4 (4^0 = 1 included)
  and n = x^2 + y^2 + z^2 + w^2, exactly as in the OEIS name.
* The quantity x + 2*y - 2*z is computed in `ℤ` (it may be negative, in which case it is not a
  power of 4); a power of 4 is 4^k with k = 0, 1, 2, ....
* Only part (i) of the conjecture is formalized; parts (ii)-(iv) are different statements.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a279612

/-- The condition in the name of A279612 on a tuple, for a given n. -/
def P (n : ℕ) (x y z w : ℕ) : Prop :=
  (∃ k : ℕ, (x : ℤ) + 2 * (y : ℤ) - 2 * (z : ℤ) = 4 ^ k) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- A279612: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

end OMA.S_oeis_a279612
open OMA.S_oeis_a279612

namespace A279612

theorem rep_of_pos {n : ℕ} (h : 0 < a n) :
    ∃ x y z w k : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x : ℤ) + 2 * ((y : ℤ) - z) = 4 ^ k := by
  unfold a at h
  obtain ⟨⟨x,y,z,w⟩, ⟨k, hk⟩, hn⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
  exact ⟨x, y, z, w, k, hn.symm, by simpa [mul_sub, ← add_sub_assoc] using hk⟩

def Claim : Prop := ∀ n : ℕ, 0 < n → (0 < a n ∧ (a n = 1 →
      (∃ k m : ℕ, m ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∧ n = 16 ^ k * m)))

/-- First assertion of Conjecture 1.1(i), arXiv:1701.05868. -/
theorem sun_restricted_of_claim (h : Claim) :
    ∀ n : ℕ, 0 < n → ∃ x y z w k : ℕ,
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x : ℤ) + 2 * ((y : ℤ) - z) = 4 ^ k :=
  fun n hn => rep_of_pos (h n hn).1

/-- Suitability of X + 2Y − 2Z, Conjecture 4.3(iv), arXiv:1604.06723. -/
theorem sun_suitable_122_of_claim (h : Claim) (n : ℕ) :
    ∃ x y z w r : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x : ℤ) + 2 * y - 2 * z = (r : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, 0, 0, 0, by decide⟩
  obtain ⟨x,y,z,w,k,hn',hk⟩ := sun_restricted_of_claim h n hn
  refine ⟨x, y, z, w, 2 ^ k, hn', ?_⟩
  rw [add_sub_assoc, ← mul_sub, hk, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_mul, Nat.mul_comm k 2, pow_mul]
  rfl

theorem square_plus_term_of_claim (h : Claim) (n : ℕ) (hn : 1 ≤ n) :
    ∃ w t : ℕ, (∃ x y z k : ℕ, t = x ^ 2 + y ^ 2 + z ^ 2 ∧
      (x : ℤ) + 2 * y - 2 * z = 4 ^ k) ∧ n = w ^ 2 + t := by
  obtain ⟨x,y,z,w,k,hn',hk⟩ := sun_restricted_of_claim h n hn
  refine ⟨w, _, ⟨x,y,z,k,rfl,?_⟩, hn'.trans (add_comm _ _)⟩
  rwa [add_sub_assoc, ← mul_sub]

theorem orthogonal_identity (x y z w : ℤ) :
    let t := x + 2*y - 2*z
    let u := 2*x + y + 2*z
    let v := 2*x - 2*y - z
    9*(x^2+y^2+z^2+w^2) - t^2 = u^2+v^2+(3*w)^2 ∧
      9*x = t + 2*u + 2*v ∧ 9*y = 2*t + u - 2*v ∧
      9*z = -2*t + 2*u - v := by
  dsimp
  constructor
  · ring
  exact ⟨by ring, by ring, by ring⟩

theorem fixed_power_obstruction :
    (∃ x y z w : ℤ, x^2+y^2+z^2+w^2 = 6 ∧ x+2*y-2*z = 1) ∧
    (¬ ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = 6 ∧ (x : ℤ)+2*y-2*z = 1) ∧
    P 6 2 1 0 1 := by
  refine ⟨⟨-1,1,0,2, by decide⟩, ?_, ⟨⟨1, by decide⟩, by decide⟩⟩
  rintro ⟨x,y,z,w,hn,ht⟩
  have hx : x ≤ 2 := by nlinarith
  have hx1 : x = 1 := by omega
  have hyz : y = z := by omega
  subst x
  subst z
  have hy : y ≤ 1 := by nlinarith
  have hw : w ≤ 2 := by nlinarith
  interval_cases y <;> interval_cases w <;> norm_num at hn

end A279612
#print axioms A279612.sun_restricted_of_claim
#print axioms A279612.sun_suitable_122_of_claim
#print axioms A279612.square_plus_term_of_claim
#print axioms A279612.orthogonal_identity
#print axioms A279612.fixed_power_obstruction
