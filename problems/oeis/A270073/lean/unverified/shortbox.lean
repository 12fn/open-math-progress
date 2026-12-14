import Mathlib

namespace FourSquareRefinement

def Good (n : ℕ) : Prop :=
  ∃ x y z : ℕ, ∃ w : ℤ, x ≤ y ∧ |w| ≤ z ∧ (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare ((x * y : ℤ) + 2 * z * w)

lemma orderPair (z w : ℤ) :
    ∃ c : ℕ, ∃ d : ℤ, |d| ≤ c ∧ (c : ℤ)^2 + d^2 = z^2 + w^2 ∧ (c : ℤ)*d = z*w := by
  suffices h : ∀ a b : ℤ, |b| ≤ |a| →
      ∃ c : ℕ, ∃ d : ℤ, |d| ≤ c ∧ (c : ℤ)^2 + d^2 = a^2 + b^2 ∧ (c : ℤ)*d = a*b by
    rcases le_total |w| |z| with h'|h'
    · exact h z w h'
    · rw [add_comm (z^2), mul_comm z]
      exact h w z h'
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact ⟨a.natAbs, b, by simpa, by simp, by rw [Int.natAbs_of_nonneg ha]⟩
  · refine ⟨a.natAbs, -b, by simpa, by simp, ?_⟩
    rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge ha), neg_mul_neg]


lemma ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x*y)
    (hn : (n : ℤ) = x^2+y^2+z^2+w^2) (hs : x*y+2*z*w = t^2) : Good n := by
  obtain ⟨c,d,hd,hcd,hprod⟩ := orderPair z w
  refine ⟨min x.natAbs y.natAbs, max x.natAbs y.natAbs, c, d,
    min_le_max, hd, ?_, t, ?_⟩
  · rw [add_assoc (_ + _), hcd, hn, add_assoc (x^2 + y^2)]
    rcases le_total x.natAbs y.natAbs with h|h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, add_comm (y^2) (x^2)]
  · rw [← Int.natCast_mul, min_mul_max, ← Int.natAbs_mul, Int.natAbs_of_nonneg hxy,
        mul_assoc (2 : ℤ), hprod, ← mul_assoc, hs, sq]


lemma firstMultiple {n N : ℤ} (h : n ∣ N) (hl : 0 < N) (hu : N < 2*n) : N = n := by
  obtain ⟨k,hk⟩ := h
  have hp : 0 < n := by omega
  have h₁ := pos_of_mul_pos_right (show 0 < n*k by omega) hp.le
  have h₂ : k < 2 := lt_of_mul_lt_mul_left (by rw [← hk]; linarith) hp.le
  rw [show k=1 by omega,mul_one] at hk
  exact hk

lemma onlyZero {n Q : ℤ} (h : n ∣ Q) (hl : -n < Q) (hu : Q < n) : Q = 0 := by
  have hd := dvd_add (dvd_refl n) h
  have he := firstMultiple hd (by omega) (by omega)
  omega

lemma normBound {n x y z w : ℤ} (h : n ∣ x^2+y^2+z^2+w^2)
    (hp : 0 < x^2+y^2+z^2+w^2) (hx : 2*x^2<n) (hy : 2*y^2<n) (hz : 2*z^2<n)
    (hw : 2*w^2<n) : n = x^2+y^2+z^2+w^2 :=
  (firstMultiple h hp (by linarith)).symm


lemma strictUpper {n x y z w : ℤ} (hn : n=x^2+y^2+z^2+w^2)
    (hz : 2*z^2<n) : x*y+2*z*w<n := by
  by_cases hy : y=0
  · subst y
    by_cases hx : x=0
    · subst x
      have hne : z ≠ w := by intro h; rw [h] at hn hz; linarith
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    nlinarith [sq_pos_of_ne_zero hx,sq_nonneg (z-w)]
  nlinarith [sq_pos_of_ne_zero hy,sq_nonneg x,sq_nonneg (x-y),sq_nonneg (z-w)]

lemma crossBound {n x y z w t : ℤ} (hn : n=x^2+y^2+z^2+w^2)
    (h : n ∣ x*y+2*z*w-t^2) (hz : 2*z^2<n) (ht : t^2<n)
    (hx : 0 ≤ x*y) (hw : 0 ≤ z*w ∨ t^2 < y^2) : x*y+2*z*w = t^2 := by
  apply sub_eq_zero.mp
  apply onlyZero h
  · rcases hw with h₁|h₁
    · linarith
    nlinarith [sq_nonneg x, sq_nonneg (z+w)]
  · linarith [strictUpper hn hz,sq_nonneg t]

def ShortVector (n : ℕ) : Prop :=
  ∃ x y z w t : ℤ, 0 ≤ x*y ∧ (0 ≤ z*w ∨ t^2 < y^2) ∧
    0 < x^2+y^2+z^2+w^2 ∧ 2*x^2<n ∧ 2*y^2<n ∧ 2*z^2<n ∧ 2*w^2<n ∧ t^2<n ∧
    (n:ℤ) ∣ x^2+y^2+z^2+w^2 ∧ (n:ℤ) ∣ x*y+2*z*w-t^2

lemma ofShortVector {n : ℕ} (h : ShortVector n) : Good n := by
  obtain ⟨x,y,z,w,t,hx,hw,hp,h₁,h₂,h₃,h₄,ht,hn,hq⟩ := h
  have he := normBound hn hp h₁ h₂ h₃ h₄
  exact ofInt x y z w t hx he (crossBound he hq h₃ ht hx hw)

