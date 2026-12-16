import RiverOrder5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

def unitTest (n : ℕ) (x y : ℤ) :=
  ∃ f : Spin, (pivot f=1 ∨ pivot f= -1) ∧ cost f x y=4*n

lemma swap (f : Spin) (x y : ℤ) :
    score n x y (base x y f) ↔ score n x y (base x y ⟨f.d,f.c,f.b,f.a⟩) := by
  simp only [score,base,Sector.left,Sector.right]
  exact or_comm

lemma reach_unit (l : List Bool) :
    ∃ f, pivot f=1 ∧ run (start x y) l=base x y f := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨⟨1,1,0,0⟩,by decide,by simp [base,start,run,Sector.left,Sector.right,Sector.cross]⟩
  | append_singleton l i ih =>
    obtain ⟨f,hf,hl⟩ := ih
    exact ⟨shear f i,by rw [preserve,hf],by rw [append,hl,act]⟩

lemma unit_of_score (hf : pivot f=1) (he : score n x y (base x y f)) : unitTest n x y := by
  rcases he with h|h
  · refine ⟨f,.inl hf,?_⟩
    simp only [base] at h
    rw [cost,hf]
    linarith
  refine ⟨⟨f.d,f.c,f.b,f.a⟩,.inr ?_,?_⟩
  · unfold pivot at *;dsimp;linarith
  have hp : pivot ⟨f.d,f.c,f.b,f.a⟩= -1 := by unfold pivot at *;dsimp;linarith
  rw [cost,hp]
  simp only [base,Sector.left,Sector.right] at h ⊢
  linarith

lemma unit_abs (he : a*b-c*d=1 ∨ a*b-c*d= -1) :
    |a| * |b|-|c| * |d|=1 ∨ |a| * |b|-|c| * |d|= -1 := by
  rw [← abs_mul,← abs_mul]
  rcases le_total 0 (a*b) with h|h <;> rcases le_total 0 (c*d) with h'|h' <;>
    rw [abs_eq_max_neg,abs_eq_max_neg] <;> omega

end FourSquareRefinement.River
