import Mathlib

/-!
# A282014: Number of ways to write n as x^2 + y^2 + z^2 + w^2 with x,y,z,w nonnegative integers such that both x and 121*x + 48*(y-z) are squares.

Source: https://oeis.org/A282014
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A282014 (Zhi-Wei Sun, Feb 04 2017): a(n) > 0 for all n
= 0,1,2,..., and a(n) = 1 only for n = 0, 16^k*m (k = 0,1,2,... and m = 8, 29, 31, 40, 94, 104,
143, 319, 671).

Conventions:
* The sequence has offset 0 (data 1, 2, 3, 3, 2, 2, 4, 2, 1, 5, 4, 3, ...). `a n` is the number of
  quadruples (x, y, z, w) of natural numbers with both x and 121*x + 48*(y-z) squares, and n = x^2
  + y^2 + z^2 + w^2, exactly as in the OEIS name.
* `a square` means the square of an integer (0 included), which is Mathlib's `IsSquare`; the
  quantity is computed in `ℤ` (with the natural variables cast), where a negative value is never a
  square.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a282014

/-- The condition in the name of A282014 on a tuple, for a given n. -/
def P (n : ℕ) (x y z w : ℕ) : Prop :=
  IsSquare x ∧ IsSquare (121 * (x : ℤ) + 48 * ((y : ℤ) - (z : ℤ))) ∧
  x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- A282014: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

end OMA.S_oeis_a282014
open OMA.S_oeis_a282014

namespace A282014

abbrev Reps (n : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

theorem finite_reps (n : ℕ) : (Reps n).Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset ?_
  rintro ⟨x, y, z, w⟩ ⟨_, _, h⟩
  change x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n at h
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  have hsq (t : ℕ) : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
  have := hsq x
  have := hsq y
  have := hsq z
  have := hsq w
  omega

/-- The coefficient-121 assertion in Sun, Restricted sums of four squares, Conjecture 4.7(ii),
with the two square roots written out and the subtraction cleared. -/
def Sun121 (n : ℕ) : Prop :=
  ∃ r s y z w : ℕ, n = r ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    s ^ 2 + 48 * z = 121 * r ^ 2 + 48 * y

theorem pos_iff_sun121 (n : ℕ) : 0 < a n ↔ Sun121 n := by
  rw [show a n = (Reps n).ncard from rfl, Set.ncard_pos (finite_reps n)]
  constructor
  · rintro ⟨⟨x, y, z, w⟩, h⟩
    change P n x y z w at h
    obtain ⟨⟨r, rfl⟩, ⟨s, hs⟩, hn⟩ := h
    refine ⟨r, s.natAbs, y, z, w, by rw [← hn]; ring, ?_⟩
    suffices ((s.natAbs : ℤ) ^ 2 + 48 * z = 121 * (r : ℤ) ^ 2 + 48 * y) by
      exact_mod_cast this
    rw [Int.natCast_natAbs, sq_abs]
    push_cast at hs
    linarith
  · rintro ⟨r, s, y, z, w, hn, hs⟩
    refine ⟨(r ^ 2, y, z, w), ?_⟩
    change P n (r ^ 2) y z w
    refine ⟨⟨r, pow_two r⟩, ⟨(s : ℤ), ?_⟩, by rw [hn]; ring⟩
    have he : (s : ℤ) ^ 2 + 48 * z = 121 * (r : ℤ) ^ 2 + 48 * y := by
      exact_mod_cast hs
    push_cast
    linarith

private theorem residues (t : ℕ) :
    (t ^ 2 % 16 = 0 ∧ 4 ∣ t) ∨ t ^ 2 % 16 = 1 ∨ t ^ 2 % 16 = 4 ∨ t ^ 2 % 16 = 9 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt t (show 0 < 16 by decide)
  interval_cases h : t % 16 <;> norm_num <;> omega

private theorem fourth_residues (t : ℕ) :
    (t ^ 4 % 16 = 0 ∧ 2 ∣ t) ∨ t ^ 4 % 16 = 1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt t (show 0 < 16 by decide)
  interval_cases h : t % 16 <;> norm_num <;> omega

theorem descend_divisibility {r y z w n : ℕ}
    (h : r ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 16 * n) :
    2 ∣ r ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w := by
  have hr := fourth_residues r
  have hy := residues y
  have hz := residues z
  have hw := residues w
  omega

theorem times_four_iff (n x y z w : ℕ) :
    P (16*n) (4*x) (4*y) (4*z) (4*w) ↔ P n x y z w := by
  unfold P
  push_cast
  constructor
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩, hn⟩
    have hd : 2 ∣ r := by
      have he : 2 ∣ r * r := by omega
      exact (Nat.prime_two.dvd_mul.mp he).elim id id
    have hd' : 2 ∣ s := by
      have he : 2 ∣ s * s := by omega
      exact (Int.prime_two.dvd_mul.mp he).elim id id
    obtain ⟨u, rfl⟩ := hd
    obtain ⟨v, rfl⟩ := hd'
    exact ⟨⟨u, by nlinarith⟩, ⟨v, by linarith⟩, by nlinarith⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩, hn⟩
    exact ⟨⟨2*r, by nlinarith⟩, ⟨2*s, by linarith⟩, by nlinarith⟩

theorem scale_count (n : ℕ) : a (16 * n) = a n := by
  change (Reps (16*n)).ncard = (Reps n).ncard
  symm
  apply Set.ncard_congr (fun t _ ↦ (4*t.1, 4*t.2.1, 4*t.2.2.1, 4*t.2.2.2))
  · rintro ⟨x,y,z,w⟩ h
    exact (times_four_iff n x y z w).mpr h
  · rintro ⟨x,y,z,w⟩ ⟨x',y',z',w'⟩ _ _ he
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨x,y,z,w⟩ h
    change P (16*n) x y z w at h
    obtain ⟨r, hr⟩ := h.1
    have hh : r^4 + y^2 + z^2 + w^2 = 16*n := by
      rw [← h.2.2, hr]
      ring
    obtain ⟨⟨u, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ := descend_divisibility hh
    have hx : x = 4 * (u ^ 2) := by rw [hr]; ring
    rw [hx] at h ⊢
    exact ⟨(u^2,b,c,d), (times_four_iff n (u^2) b c d).mp h, rfl⟩

theorem scale_pow (n k : ℕ) : a (16 ^ k * n) = a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, scale_count, ih]

theorem eventual_pos_iff_sun121 :
    (∃ B : ℕ, ∀ n : ℕ, B ≤ n → 0 < a n) ↔ ∀ n : ℕ, Sun121 n := by
  constructor
  · rintro ⟨B, hB⟩ n
    by_cases hn : n = 0
    · subst n
      exact ⟨0,0,0,0,0, by norm_num, by norm_num⟩
    have hpow (k : ℕ) : k + 1 ≤ 16 ^ k := by
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    have hle : B ≤ 16 ^ B * n :=
      (Nat.le_succ B).trans ((hpow B).trans (Nat.le_mul_of_pos_right _ (by omega)))
    apply (pos_iff_sun121 n).mp
    rw [← scale_pow n B]
    exact hB _ hle
  · intro h
    exact ⟨0, fun n _ ↦ (pos_iff_sun121 n).mpr (h n)⟩

theorem target_implies_sun121
    (h : ∀ n : ℕ, 0 < a n ∧ (a n = 1 →
      n = 0 ∨
      (∃ k m : ℕ, m ∈ ({8, 29, 31, 40, 94, 104, 143, 319, 671} : Finset ℕ) ∧
      n = 16 ^ k * m))) :
    ∀ n : ℕ, Sun121 n :=
  fun n ↦ (pos_iff_sun121 n).mp (h n).1

theorem restricted_failure_29 (r v w : ℕ) (c : ℕ) (hc : c = 1 ∨ c = 3) :
    w^2 + 2*v^2 + c*r^4 ≠ 29 := by
  have finite_check : ∀ i : Fin 3, ∀ j : Fin 4, ∀ k : Fin 6,
      k.val^2 + 2*j.val^2 + i.val^4 ≠ 29 ∧
      k.val^2 + 2*j.val^2 + 3*i.val^4 ≠ 29 := by decide
  intro h
  have h1 : 1 ≤ c := by omega
  have h2 : r^4 ≤ c*r^4 := Nat.le_mul_of_pos_left _ h1
  have hr : r < 3 := by
    by_contra! h3
    have h4 : 3^4 ≤ r^4 := Nat.pow_le_pow_left h3 4
    omega
  have hv : v < 4 := by nlinarith
  have hw : w < 6 := by nlinarith
  have ht := finite_check ⟨r,hr⟩ ⟨v,hv⟩ ⟨w,hw⟩
  rcases hc with rfl | rfl
  · exact ht.1 (by simpa only [one_mul] using h)
  · exact ht.2 h

theorem represented_29 : P 29 0 5 2 0 :=
  ⟨⟨0, rfl⟩, ⟨12, by norm_num⟩, by norm_num⟩

end A282014
