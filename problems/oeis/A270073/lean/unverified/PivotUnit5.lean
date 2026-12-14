import PivotCost5
namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma fits_left (hf : pivot f≠0) (hs : 0≤x*y) (hl : pivot f ∣ left f x y)
    (he : cost f x y=4*pivot f^2*n) : Fits n f x y := by
  refine ⟨hf,hs,hl,?_,he⟩
  obtain ⟨z,hz⟩ := hl
  rw [cost,hz] at he
  apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  exact ⟨(n:ℤ)-(x^2+y^2+z^2),by linear_combination he⟩

lemma unimodular (hp : pivot f=1 ∨ pivot f= -1) (hs : 0≤x*y)
    (he : A f*x^2+2*B f*x*y+C f*y^2=4*n) : Good n := by
  apply Fits.good (f:=f) (x:=x) (y:=y)
  apply fits_left (by omega) hs
  · rcases hp with h|h <;> simp [h]
  rw [form,he]
  rcases hp with h|h <;> rw [h] <;> ring

lemma Apos (hp : pivot f≠0) : 0<A f := by unfold A; positivity

lemma solution (hp : pivot f≠0) :
    cost f x y=4*pivot f^2*n ↔
      ∃ L : ℤ, L^2+f.K*y^2=A f*n ∧ A f*x+B f*y=2*pivot f*L := by
  have he := complete f x y
  constructor
  · intro h
    rw [h] at he
    have hd : (2*pivot f)^2 ∣ (A f*x+B f*y)^2 :=
      ⟨A f*n-f.K*y^2,by linear_combination -he⟩
    obtain ⟨L,hL⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
    refine ⟨L,?_,hL⟩
    rw [hL] at he
    apply mul_left_cancel₀ (show (4:ℤ)*pivot f^2≠0 by positivity)
    linear_combination -he
  rintro ⟨L,hL,hx⟩
  apply mul_left_cancel₀ (Apos hp).ne'
  rw [hx] at he
  linear_combination he+4*pivot f^2*hL

end FourSquareRefinement.Sector
