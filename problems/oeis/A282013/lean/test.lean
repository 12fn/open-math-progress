import Mathlib

/-!
# A282013: Number of ways to write n as x^2 + y^2 + z^2 + w^2 with x,y,z,w nonnegative integers such that both x and 49*x + 48*(y-z) are squares.

Source: https://oeis.org/A282013
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A282013 (Zhi-Wei Sun, Feb 04 2017): a(n) > 0 for all n
= 0,1,2,..., and a(n) = 1 only for n = 0, 16^k*m (k = 0,1,2,... and m = 5, 8, 14, 31, 47, 71, 79,
143, 248, 463, 1039).

Conventions:
* The sequence has offset 0 (data 1, 2, 3, 3, 2, 1, 3, 2, 1, 4, 4, 2, ...). `a n` is the number of
  quadruples (x, y, z, w) of natural numbers with both x and 49*x + 48*(y-z) squares, and n = x^2
  + y^2 + z^2 + w^2, exactly as in the OEIS name.
* `a square` means the square of an integer (0 included), which is Mathlib's `IsSquare`; the
  quantity is computed in `ℤ` (with the natural variables cast), where a negative value is never a
  square.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a282013

/-- The condition in the name of A282013 on a tuple, for a given n. -/
def P (n : ℕ) (x y z w : ℕ) : Prop :=
  IsSquare x ∧ IsSquare (49 * (x : ℤ) + 48 * ((y : ℤ) - (z : ℤ))) ∧
  x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- A282013: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

def reps (n : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

theorem finite_reps (n : ℕ) : (reps n).Finite := by
  have h := Set.finite_Iic n
  refine (h.prod (h.prod (h.prod h))).subset ?_
  rintro ⟨x,y,z,w⟩ ⟨_, _, he⟩
  change x^2 + y^2 + z^2 + w^2 = n at he
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  subst n
  exact ⟨by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x],
    by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) y],
    by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) z],
    by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) w]⟩


def Sun49 (n : ℕ) : Prop :=
  ∃ x y z w u v : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ x = u^2 ∧
    49 * (x : ℤ) + 48 * ((y : ℤ) - z) = (v : ℤ)^2

theorem pos_iff_sun49 (n : ℕ) : 0 < a n ↔ Sun49 n := by
  change 0 < (reps n).ncard ↔ _
  rw [Set.ncard_pos (finite_reps n)]
  constructor
  · rintro ⟨⟨x,y,z,w⟩, ⟨u,hu⟩, ⟨v,hv⟩, he⟩
    refine ⟨x,y,z,w,u,v.natAbs,he.symm,hu.trans (sq u).symm,hv.trans ?_⟩
    rw [Int.natCast_natAbs, sq_abs, sq]
  · rintro ⟨x,y,z,w,u,v,he,hu,hv⟩
    exact ⟨(x,y,z,w), ⟨u,hu.trans (sq u)⟩, ⟨(v : ℤ),hv.trans (sq _)⟩, he.symm⟩


theorem square_mod_eight (x : ℕ) :
    (2 ∣ x ∧ (x^2 % 8 = 0 ∨ x^2 % 8 = 4)) ∨ (¬ 2 ∣ x ∧ x^2 % 8 = 1) := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 8)
  generalize he : x % 8 = r at *
  interval_cases r <;> norm_num <;> omega

theorem four_even {x y z w : ℕ} (h : 4 ∣ x^2 + y^2 + z^2 + w^2)
    (h' : 2 ∣ x ∨ 8 ∣ x^2 + y^2 + z^2 + w^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  have hx := square_mod_eight x
  have hy := square_mod_eight y
  have hz := square_mod_eight z
  have hw := square_mod_eight w
  omega


theorem divisible_by_four {n x y z w : ℕ} (p : P (16*n) x y z w) :
    4 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w := by
  obtain ⟨hx,_,he⟩ := p
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ :=
    four_even (x:=x) (y:=y) (z:=z) (w:=w) (by rw [he]; omega) (Or.inr (by rw [he]; omega))
  have ha : 2 ∣ a := by
    obtain ⟨u,hu⟩ := hx
    have h : 2 ∣ u*u := by rw [← hu]; omega
    obtain ⟨k,hk⟩ := (Nat.prime_two.dvd_mul.mp h).elim id id
    exact ⟨k*k, by rw [hk] at hu; nlinarith⟩
  have hh : a^2 + b^2 + c^2 + d^2 = 4*n := by nlinarith
  have := four_even (x:=a) (y:=b) (z:=c) (w:=d) (by rw [hh]; omega) (Or.inl ha)
  omega


theorem square_cancel_four {R : Type*} [CommSemiring R] [IsCancelMulZero R]
    (hp : Prime (2 : R)) (u : R) : IsSquare (4*u) ↔ IsSquare u := by
  constructor
  · rintro ⟨v,hv⟩
    have hd : (2:R) ∣ v*v := ⟨2*u, by rw [← hv]; ring⟩
    obtain ⟨k,rfl⟩ := (hp.dvd_or_dvd hd).elim id id
    refine ⟨k,mul_left_cancel₀ (mul_ne_zero hp.ne_zero hp.ne_zero) ?_⟩
    calc
      2*2*u = 4*u := by ring
      _ = 2*k*(2*k) := hv
      _ = 2*2*(k*k) := by ring
  · rintro ⟨v,rfl⟩
    exact ⟨2*v,by ring⟩

theorem scale_iff (n x y z w : ℕ) :
    P (16*n) (4*x) (4*y) (4*z) (4*w) ↔ P n x y z w := by
  unfold P
  push_cast
  rw [show 49 * (4 * (x:ℤ)) + 48 * (4 * (y:ℤ) - 4 * (z:ℤ)) =
      4 * (49 * (x:ℤ) + 48 * ((y:ℤ) - z)) by ring,
    square_cancel_four Nat.prime_two.prime,
    square_cancel_four Int.prime_two]
  have he : (4*x)^2 + (4*y)^2 + (4*z)^2 + (4*w)^2 = 16*(x^2+y^2+z^2+w^2) := by ring
  rw [he, Nat.mul_right_inj (by decide : (16 : ℕ) ≠ 0)]


def scale (t : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (4*t.1,4*t.2.1,4*t.2.2.1,4*t.2.2.2)

theorem scale_image (n : ℕ) : scale '' reps n = reps (16*n) := by
  ext ⟨x,y,z,w⟩
  constructor
  · rintro ⟨⟨a,b,c,d⟩,hp,he⟩
    rw [← he]
    exact (scale_iff n a b c d).mpr hp
  · intro hp
    change P (16*n) x y z w at hp
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ := divisible_by_four hp
    exact ⟨(a,b,c,d), (scale_iff n a b c d).mp hp, rfl⟩

theorem a_sixteen (n : ℕ) : a (16*n) = a n := by
  change (reps (16*n)).ncard = (reps n).ncard
  rw [← scale_image]
  apply Set.ncard_image_of_injective
  rintro ⟨x,y,z,w⟩ ⟨a,b,c,d⟩ he
  simpa [scale] using he

theorem a_sixteen_pow (k n : ℕ) : a (16^k*n) = a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, a_sixteen, ih]


theorem eventual_positivity_iff_sun49 :
    (∃ N : ℕ, ∀ n ≥ N, 0 < a n) ↔ ∀ n, Sun49 n := by
  constructor
  · rintro ⟨N,h⟩ n
    by_cases hn : n = 0
    · subst n
      exact ⟨0,0,0,0,0,0,by norm_num⟩
    have hb : N ≤ 16^N * n := by
      have hg : N < 16^N := Nat.lt_pow_self (by decide : 1 < 16)
      exact hg.le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn))
    have ha := h _ hb
    rwa [a_sixteen_pow, pos_iff_sun49] at ha
  · exact fun h => ⟨0, fun n _ => (pos_iff_sun49 n).mpr (h n)⟩

theorem target_implies_sun49 (h : ∀ n : ℕ, 0 < a n ∧ (a n = 1 →
      n = 0 ∨
      (∃ k m : ℕ, m ∈ ({5, 8, 14, 31, 47, 71, 79, 143, 248, 463, 1039} : Finset ℕ) ∧ n = 16 ^ k * m))) :
    ∀ n, Sun49 n :=
  fun n => (pos_iff_sun49 n).mp (h n).1

end OMA.S_oeis_a282013
