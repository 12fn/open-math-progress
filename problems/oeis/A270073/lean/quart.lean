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


lemma inverseQuartic {n : ℕ} (x z t h A : ℤ) (hA : A = x^2 + 4*z^2) (hpos : 0 < A)
    (hn : A * ((n:ℤ)-x^2-z^2) = t^4+h^2)
    (hy : A ∣ x*t^2+2*z*h) (hw : A ∣ 2*z*t^2-x*h)
    (hs : 0 ≤ x*(x*t^2+2*z*h)) : Good n := by
  obtain ⟨y,hy⟩ := hy
  obtain ⟨w,hw⟩ := hw
  have hxy : 0 ≤ x*y := by
    apply nonneg_of_mul_nonneg_right _ hpos
    rw [← mul_assoc,mul_comm A,mul_assoc,← hy]
    exact hs
  have he : x*y+2*z*w=t^2 := by
    apply mul_left_cancel₀ hpos.ne'
    linear_combination -x*hy - 2*z*hw - t^2*hA
  have hf : 2*z*y-x*w=h := by
    apply mul_left_cancel₀ hpos.ne'
    linear_combination -2*z*hy + x*hw - h*hA
  refine ofInt x y z w t hxy ?_ he
  rw [← hf, show t^4=(t^2)^2 by ring,← he] at hn
  apply mul_left_cancel₀ hpos.ne'
  linear_combination hn - (y^2+w^2)*hA

lemma chooseSign {A x z n t h : ℤ} (hp : Prime A) (hA : A = x^2+4*z^2)
    (hn : A * (n-x^2-z^2) = t^4+h^2) :
    A ∣ x*t^2+2*z*h ∨ A ∣ x*t^2+2*z*(-h) := by
  apply hp.dvd_or_dvd
  refine ⟨x^2*(n-x^2-z^2)-h^2,?_⟩
  linear_combination -x^2*hn + h^2*hA


def PrimeQuartic (n : ℕ) : Prop :=
  ∃ x z t h A : ℤ, A = x^2+4*z^2 ∧ Prime A ∧ 0 < x ∧ x < A ∧
    A*((n:ℤ)-x^2-z^2)=t^4+h^2 ∧ |2*z*h| ≤ x*t^2

lemma ofPrimeQuartic {n : ℕ} (h : PrimeQuartic n) : Good n := by
  obtain ⟨x,z,t,h,A,hA,hp,hx,hxA,hn,hs⟩ := h
  have hnd : ¬ A ∣ x := fun h => (not_le.mpr hxA) (Int.le_of_dvd hx h)
  have finish (b : ℤ) (hb : b^2=h^2) (hd : A ∣ x*t^2+2*z*b) (he : 0 ≤ x*t^2+2*z*b) :
      Good n := by
    refine inverseQuartic x z t b A hA (hx.trans hxA) (by rw [hb,hn]) hd ?_
      (mul_nonneg hx.le he)
    apply (hp.dvd_or_dvd (b := 2*z*t^2-x*b) (a := x) ?_).resolve_left hnd
    obtain ⟨r,hr⟩ := hd
    refine ⟨2*z*r-b,?_⟩
    linear_combination 2*z*hr + b*hA
  rcases chooseSign hp hA hn with hd|hd
  · exact finish h rfl hd (by linarith [(abs_le.mp hs).1])
  · exact finish (-h) (neg_sq h) hd (by linarith [(abs_le.mp hs).2])

lemma quarticIdentity {n x y z w t : ℤ} (hn : n=x^2+y^2+z^2+w^2)
    (ht : x*y+2*z*w=t^2) :
    (x^2+4*z^2)*(n-x^2-z^2) = t^4+(2*z*y-x*w)^2 := by
  rw [hn, show t^4=(t^2)^2 by ring, ← ht]
  ring

