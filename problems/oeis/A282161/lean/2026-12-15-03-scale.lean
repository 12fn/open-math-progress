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
namespace A282161
open OMA.S_oeis_a282161

abbrev Quad := ℕ × ℕ × ℕ × ℕ
def reps (n : ℕ) : Set Quad := {v | P n v.1 v.2.1 v.2.2.1 v.2.2.2}

lemma finite_reps (n : ℕ) : (reps n).Finite := by
  apply (Set.finite_Iic ((n,n,n,n) : Quad)).subset
  rintro ⟨x, y, z, w⟩ ⟨_, _, _, e⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  dsimp at e
  have b (i : ℕ) : i ≤ i^2 := Nat.le_self_pow (by decide) _
  exact ⟨(b x).trans (by omega), (b y).trans (by omega),
    (b z).trans (by omega), (b w).trans (by omega)⟩

lemma square8 (a : ℕ) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 8)
  interval_cases a % 8 <;> decide

lemma even_of_eight {x y z w : ℕ} (e : 8 ∣ x^2+y^2+z^2+w^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  have h (r : ℕ) (h : 2 ∣ r^2) : 2 ∣ r := Nat.prime_two.dvd_of_dvd_pow h
  have hx := square8 x
  have hy := square8 y
  have hz := square8 z
  have hw := square8 w
  exact ⟨h x (by omega), h y (by omega), h z (by omega), h w (by omega)⟩

lemma even_of_four {y z w : ℕ} (e : 4 ∣ y^2+z^2+w^2) :
    2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  have h (r : ℕ) (h : 2 ∣ r^2) : 2 ∣ r := Nat.prime_two.dvd_of_dvd_pow h
  have hy := square8 y
  have hz := square8 z
  have hw := square8 w
  exact ⟨h y (by omega), h z (by omega), h w (by omega)⟩

lemma cancel_sq16 {b : ℤ} (hb : IsSquare (16*b)) : IsSquare b := by
  obtain ⟨q, hq⟩ := hb
  obtain ⟨s, rfl⟩ := Int.prime_two.dvd_of_dvd_pow (a := q) (n := 2)
    (by rw [pow_two, ← hq]; omega)
  have e : s^2 = 4*b := by linarith
  obtain ⟨t, rfl⟩ := Int.prime_two.dvd_of_dvd_pow (a := s) (n := 2) (by rw [e]; omega)
  exact ⟨t, by linarith⟩

def scale (v : Quad) : Quad := (4*v.1, 4*v.2.1, 4*v.2.2.1, 4*v.2.2.2)

lemma scale_mem {n : ℕ} {v : Quad} (hv : v ∈ reps n) : scale v ∈ reps (16*n) := by
  obtain ⟨x,y,z,w⟩ := v
  change P n x y z w at hv
  obtain ⟨hw, ⟨t, rfl⟩, ⟨q, hq⟩, e⟩ := hv
  change P (16*n) (4*(t*t)) (4*y) (4*z) (4*w)
  refine ⟨by omega, ⟨2*t, by ring⟩, ⟨4*q, ?_⟩, by rw [← e]; ring⟩
  push_cast at *
  linear_combination 16*hq

lemma scale_surj {n : ℕ} {v : Quad} (hv : v ∈ reps (16*n)) :
    ∃ u ∈ reps n, scale u = v := by
  obtain ⟨x,y,z,w⟩ := v
  change P (16*n) x y z w at hv
  obtain ⟨hw, ⟨t, rfl⟩, hq, e⟩ := hv
  obtain ⟨ht, ⟨j,rfl⟩, ⟨k,rfl⟩, ⟨l,rfl⟩⟩ := even_of_eight (x := t*t)
    (y := y) (z := z) (w := w) (by rw [e]; omega)
  obtain ⟨r,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ t^2 by rwa [pow_two])
  have e' : 4 * (r*r)^2 + (j^2+k^2+l^2) = 4*n := by linarith
  obtain ⟨⟨y,rfl⟩, ⟨z,rfl⟩, ⟨w,rfl⟩⟩ := even_of_four (y := j) (z := k) (w := l) (by omega)
  refine ⟨(r*r,y,z,w), ?_, ?_⟩
  · change P n (r*r) y z w
    refine ⟨by omega, ⟨r,rfl⟩, cancel_sq16 ?_, by linarith⟩
    push_cast at hq ⊢
    convert hq using 1
    ring
  · simp only [scale, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

theorem count_scale (n : ℕ) : a (16*n) = a n := by
  change (reps (16*n)).ncard = (reps n).ncard
  symm
  apply Set.ncard_congr (fun v _ => scale v) (fun _ => scale_mem) _ (fun _ h => by obtain ⟨u,hu,e⟩ := scale_surj h; exact ⟨u,hu,e⟩)
  rintro ⟨x,y,z,w⟩ ⟨x',y',z',w'⟩ _ _ hh
  simpa [scale] using hh
