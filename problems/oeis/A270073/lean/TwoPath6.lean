import TwoFactor6
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}
open PivotMin
variable {s : State}


lemma Data.read (h : Data n x y f z w) (he : base x y f=scaled 2 s) :
    score n x y s := by
  have hm := h.det
  rw [abs_eq_max_neg] at hm
  simp only [base,scaled,State.mk.injEq,h.L,h.R] at he
  left
  rw [h.N]
  rcases (by omega : pivot f=2 ∨ pivot f= -2) with e|e <;> rw [e] at he
  · rw [show s.A=z by omega,show s.C=2*w by omega];ring
  rw [show s.A= -z by omega,show s.C= -2*w by omega];ring

lemma reach_signed (hg : |pivot g|=1) (he : score n x y (change s g)) :
    ∃ t : State, (t=s ∨ t=⟨s.A,-s.B,s.C⟩) ∧ success n x y t := by
  rw [abs_eq_max_neg] at hg
  rcases (by omega : pivot g=1 ∨ pivot g= -1) with h|h
  · exact reach h he
  apply reach (g:=⟨g.d,g.c,g.b,g.a⟩)
  · simp only [pivot] at h ⊢;linarith
  exact Or.symm he

lemma Data.path (h : Data n x y f z w) :
    ∃ s, seed x y s ∧ success n x y s := by
  obtain ⟨s,r,g,hs,hr,hf⟩ := h.rows.factor
  obtain ⟨hm,he⟩ := hr.product g
  rw [← hf] at hm he
  have hd := h.det
  rw [hm,abs_mul] at hd
  norm_num at hd
  obtain ⟨t,ht,hw⟩ := reach_signed (g:=g) (by omega) (h.read he)
  refine ⟨t,?_,hw⟩
  rcases ht with rfl|rfl
  · exact hs
  simp only [seed] at hs ⊢
  omega

end FourSquareRefinement.TwoPivot
