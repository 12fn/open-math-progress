import TwoBase6
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}

lemma square (a : ℤ) : a^2%4=a%2 := by
  have h := Circle.sq8 a
  have he : a^2%2=a%2 := by
    rw [sq,Int.mul_emod]
    rcases (by omega : a%2=0 ∨ a%2=1) with e|e <;> rw [e] <;> decide
  omega

lemma term (a x : ℤ) : (a^2*x)%4=if a%2=1 then x%4 else 0 := by
  rw [Int.mul_emod,square]
  split <;> rename_i h
  · simp [h]
  simp [show a%2=0 by omega]

lemma odd_term (ha : a%2=1) (x : ℤ) : (a^2*x)%8=x%8 := by
  have := square a
  have := Circle.sq8 a
  rw [Int.mul_emod,show a^2%8=1 by omega]
  simp

lemma Data.mod_four (h : Data n x y f z w) (hn : n%4=3) :
    x%2+y%2+z%2+w%2=3 ∧ (f.c^2*y)%4=(f.a^2*x+2*z)%4 ∧
    (f.b^2*y)%4=(f.d^2*x)%4 := by
  have hh := h.det
  rw [abs_eq_max_neg] at hh
  have he := h.N
  have hl := h.L
  have hr := h.R
  unfold Sector.left at hl
  unfold Sector.right at hr
  refine ⟨?_,?_⟩
  · have h₁ := square x
    have h₂ := square y
    have h₃ := square z
    have h₄ := square w
    omega
  rcases (by omega : pivot f=2 ∨ pivot f= -2) with e|e <;>
    rw [e] at hl hr <;> constructor <;> omega

end FourSquareRefinement.TwoPivot
