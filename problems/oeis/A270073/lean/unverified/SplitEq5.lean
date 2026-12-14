import FullR4
namespace FourSquareRefinement.SplitConic

variable {F : Type} [Field F] {A B D x y t : F}

def lhs (A B D x y : F) := 2*A*x+(B+D)*y
def quad (A B x y : F) := A*(x^2-y^2)+B*x*y

lemma product (hd : D^2=B^2+4*A^2) (x y : F) :
    lhs A B D x y * lhs A B (-D) x y = 4*A*quad A B x y := by
  unfold lhs quad
  linear_combination -y^2 * hd

lemma factored (h2 : (2:F)≠0) (ha : A≠0) (hd : D^2=B^2+4*A^2) (ht : t≠0) :
    t^2=quad A B x y ↔ ∃ h : F, h≠0 ∧ lhs A B D x y=2*A*h*t ∧
      lhs A B (-D) x y=2*t/h := by
  have h4 : (4:F)≠0 := by rw [show (4:F)=2*2 by ring]; exact mul_ne_zero h2 h2
  constructor
  · intro h
    have e := product hd x y
    rw [← h] at e
    have hl := left_ne_zero_of_mul (show lhs A B D x y * lhs A B (-D) x y ≠ 0 by
      rw [e]; exact mul_ne_zero (mul_ne_zero h4 ha) (pow_ne_zero 2 ht))
    refine ⟨lhs A B D x y / (2*A*t),div_ne_zero hl (mul_ne_zero (mul_ne_zero h2 ha) ht),?_,?_⟩
    · field_simp
    field_simp
    linear_combination e
  rintro ⟨h,hh,e,f⟩
  apply mul_left_cancel₀ (mul_ne_zero h4 ha)
  rw [← product hd,e,f]
  field_simp <;> ring

end FourSquareRefinement.SplitConic
