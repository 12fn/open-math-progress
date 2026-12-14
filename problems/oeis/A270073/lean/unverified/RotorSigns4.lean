import RotorPrime4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

def pairOK (x y : ℤ) := IsSquare (|x|+2*|y|) ∨ IsSquare (|x|-2*|y|)
def okay (x y : ℤ) := pairOK x y ∨ pairOK y x
def hit (w : ℍ[ℤ]) := okay (w.re*w.imI) (w.imJ*w.imK)

lemma pair_good {x y z u : ℤ} (h : pairOK (x*y) (z*u))
    (hn : (n:ℤ)=x^2+y^2+z^2+u^2) : Good n := by
  rcases h with ⟨t,h⟩|⟨t,h⟩
  · refine ofInt |x| |y| |z| |u| t (by positivity) (by simpa only [sq_abs] using hn) ?_
    rw [abs_mul,abs_mul] at h
    rw [mul_assoc (2:ℤ),h,sq]
  refine ofInt |x| |y| |z| (-|u|) t (by positivity) (by simpa only [neg_sq,sq_abs] using hn) ?_
  rw [abs_mul,abs_mul] at h
  rw [mul_neg,mul_assoc (2:ℤ),← sub_eq_add_neg,h,sq]

lemma hit_good (hw : normSq w=n) (h : hit w) : Good n := by
  rw [normSq_def'] at hw
  rcases h with h|h
  · exact pair_good h hw.symm
  exact pair_good h (by rw [← hw]; ring)

lemma accepts_hit (ha : accepts w) : hit w := by
  left
  obtain ⟨hx,h⟩ := ha
  rw [mul_assoc (2:ℤ)] at h
  rcases le_total 0 (w.imJ*w.imK) with hy|hy
  · left; rwa [abs_of_nonneg hx,abs_of_nonneg hy]
  right; rwa [abs_of_nonneg hx,abs_of_nonpos hy,mul_neg,sub_neg_eq_add]


end FourSquareRefinement.Rotor
