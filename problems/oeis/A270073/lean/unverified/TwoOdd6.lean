import TwoMod6
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}

lemma Data.odd_case (h : Data n x y f z w) (hn : n%4=3)
    (hu : ¬unitTest n x y) :
    x%2=1 ∧ y%2=1 ∧ f.b%2=1 ∧ f.d%2=1 ∧
    f.a%2=f.c%2 ∧ z%2=0 ∧ w%2=1 := by
  obtain ⟨hp,hl,hr⟩ := h.mod_four hn
  rw [Int.add_emod,term,term] at hl
  rw [term,term] at hr
  have h₀ : ¬(2 ∣ f.b ∧ 2 ∣ f.d) := fun ⟨a,b⟩ => hu (h.halve a b)
  split_ifs at hr hl <;> omega

lemma Data.five (h : Data n x y f z w) (hn : n%4=3)
    (hu : ¬unitTest n x y) : (x*y)%8=5 := by
  obtain ⟨hx,_,hb,hd,_,_,hw⟩ := h.odd_case hn hu
  have hh := h.det
  rw [abs_eq_max_neg] at hh
  have hr := h.R
  unfold Sector.right at hr
  have hy : y=x+4+8*((y-x-4)/8) := by
    have h₁ := odd_term hb y
    have h₂ := odd_term hd x
    rcases (by omega : pivot f=2 ∨ pivot f= -2) with e|e <;>
      rw [e] at hr <;> omega
  rw [hy,show x*(x+4+8*((y-x-4)/8))=x^2+4*x+8*(x*((y-x-4)/8)) by ring]
  have h₂ := square x
  have h₃ := Circle.sq8 x
  omega

end FourSquareRefinement.TwoPivot
