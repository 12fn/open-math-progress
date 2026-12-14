import PivotBound5
namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

structure Fits (n : ℕ) (f : Spin) (x y : ℤ) : Prop where
  pivot_ne : pivot f≠0
  sign : 0≤x*y
  first : pivot f ∣ left f x y
  second : 2*pivot f ∣ right f x y
  value : cost f x y=4*pivot f^2*n

theorem Fits.good (h : Fits n f x y) : Good n := by
  have hm := h.pivot_ne
  obtain ⟨z,hz⟩ := h.first
  obtain ⟨w,hw⟩ := h.second
  have he : cross f x y^2=pivot f^2*(x*y+2*z*w) := by
    rw [identity,hz,hw];ring
  obtain ⟨t,ht⟩ := (Circle.cancel_square hm _).mp
    (show IsSquare (pivot f^2*(x*y+2*z*w)) by rw [← he];exact IsSquare.sq _)
  refine ofInt x y z w t h.sign ?_ (by rw [ht,sq])
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (4:ℤ)≠0) (pow_ne_zero 2 hm))
  have hv := h.value
  rw [cost,hz,hw] at hv
  linear_combination -hv

lemma fits_of (hf : f.Contains v) (hp : pivot f≠0) (hx : 0≤v.x*v.y) (hn : v.N=n) :
    Fits n f v.x v.y := by
  obtain ⟨hz,hw,_⟩ := coords (kernel hf.choose_spec)
  refine ⟨hp,hx,⟨v.z,hz.symm⟩,⟨v.w,hw.symm⟩,?_⟩
  rw [cost,← hz,← hw,← hn,N];ring

theorem fits_iff (hn : n%8=7) :
    Good n ↔ ∃ (f : Spin) (x y : ℤ), Tight n f ∧ pivot f^2≤n ∧ Fits n f x y := by
  constructor
  · intro hg
    obtain ⟨f,hf,v,hv,hx,he⟩ := tightOfGood (by omega : 0<n) hg
    exact ⟨f,v.x,v.y,hf,by linarith [pivot_bound f,hf.height],
      fits_of hv (no_aligned (by omega) hv) hx he⟩
  rintro ⟨f,x,y,_,_,h⟩
  exact h.good

end FourSquareRefinement.Sector
