import SatBasis5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}

lemma cramer (p : ℕ) (b b' : Point) (A B C D l : ℤ) :
    let u := b.comb b' A B
    let v := u.comb (b.comb b' C D) l p
    let R := b.comb b p 0
    u.comb v (p*D+l*B) (-B)=R.comb R (A*D-B*C) 0 := by
  simp only [comb,Point.mk.injEq];and_intros <;> ring

lemma ray_large (p : ℕ) (a b : Point) : ray p a (b.comb b p 0) :=
  ⟨0,b,by simp [comb]⟩

namespace Setup
variable (h : Setup p m a)
include h

lemma det_dvd {b' : Point} {A B C D l : ℤ}
    (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v)
    (h₁ : u=b.comb b' A B) (h₂ : v=u.comb (b.comb b' C D) l p)
    (hd : A*D-B*C≠0) : A*D-B*C ∣ B ∧ A*D-B*C ∣ (p:ℤ)*D := by
  subst v u
  obtain ⟨h₃,h₄⟩ := h.saturated hu hv hne (ray_large p a b) hd (cramer p b b' A B C D l)
  rw [dvd_neg] at h₄
  exact ⟨h₄,(dvd_add_left (dvd_mul_of_dvd_right h₄ l)).mp h₃⟩

end Setup

end FourSquareRefinement.Shortest
