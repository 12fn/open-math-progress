import FullTail5
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}

structure Data (n : ℕ) (x y : ℤ) (f : Spin) (z w : ℤ) : Prop where
  det : |pivot f|=2
  L : Sector.left f x y=pivot f*z
  R : Sector.right f x y=2*pivot f*w
  N : (n:ℤ)=x^2+y^2+z^2+w^2

lemma data_of (h : Fits n f x y) (hd : |pivot f|=2) :
    ∃ z w, Data n x y f z w := by
  obtain ⟨z,hz⟩ := h.first
  obtain ⟨w,hw⟩ := h.second
  refine ⟨z,w,hd,hz,hw,?_⟩
  have hv := h.value
  rw [cost,hz,hw] at hv
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (4:ℤ)≠0) (pow_ne_zero 2 h.pivot_ne))
  linear_combination -hv

lemma Data.halve (h : Data n x y f z w) (hb : 2 ∣ f.b) (hd : 2 ∣ f.d) :
    unitTest n x y := by
  obtain ⟨i,hi⟩ := hb
  obtain ⟨j,hj⟩ := hd
  let g : Spin := ⟨j,f.c,i,f.a⟩
  have hm : 2*pivot g= -pivot f := by simp only [g,pivot,hi,hj];ring
  have hh := h.det
  rw [abs_eq_max_neg] at hh
  have hl : 4*Sector.left g x y=2*pivot f*w := by
    rw [← h.R];simp only [g,Sector.left,Sector.right,hi,hj];ring
  have hr : Sector.right g x y=pivot f*z := h.L
  refine ⟨g,by omega,?_⟩
  have he : Sector.left g x y= -pivot g*w := by nlinarith only [hl,congrArg (fun q => q*w) hm]
  have ht : Sector.right g x y= -2*pivot g*z := by linear_combination hr+z*hm
  rw [cost,he,ht,h.N]
  rcases (by omega : pivot g=1 ∨ pivot g= -1) with hp|hp <;> rw [hp] <;> ring

end FourSquareRefinement.TwoPivot
