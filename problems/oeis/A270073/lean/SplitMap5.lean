import SplitEq5
namespace FourSquareRefinement.SplitConic

variable {F : Type} [Field F] {A B D x y t h : F}
def X (A B D h : F) := ((D-B)*h+(D+B)/(A*h))/(2*D)
def Y (A D h : F) := (A*h-1/h)/D

lemma linear (h2 : (2:F)≠0) (ha : A≠0) (hd : D≠0) (hh : h≠0) :
    (lhs A B D x y=2*A*h*t ∧ lhs A B (-D) x y=2*t/h) ↔
      x=X A B D h*t ∧ y=Y A D h*t := by
  unfold lhs X Y
  constructor
  · rintro ⟨e,f⟩
    rw [eq_div_iff hh] at f
    constructor
    · field_simp
      apply mul_left_cancel₀ h2
      linear_combination ((D-B)*h)*e+(D+B)*f
    field_simp
    apply mul_left_cancel₀ h2
    linear_combination h*e-f
  rintro ⟨rfl,rfl⟩
  constructor <;> field_simp <;> ring

theorem param (h2 : (2:F)≠0) (ha : A≠0) (hd : D^2=B^2+4*A^2)
    (hd' : D≠0) (ht : t≠0) :
    t^2=quad A B x y ↔ ∃ h : F, h≠0 ∧ x=X A B D h*t ∧ y=Y A D h*t := by
  rw [factored h2 ha hd ht]
  exact exists_congr fun _ => and_congr_right fun hh => linear h2 ha hd' hh

end FourSquareRefinement.SplitConic
