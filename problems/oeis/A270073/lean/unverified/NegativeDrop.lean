import PositiveDrop
namespace FourSquareRefinement.Path
open Point

variable {x y z w t : ℤ}

lemma downC (hx : 0 < x) (hz : x<2*z) (hw : w<0) (hy : 0 ≤ y+2*w) :
    Down ⟨x,y,z,w,t⟩ .c := by
  have hm : |x-z| < |z| := by rw [abs_of_pos (show 0<z by omega),abs_lt]; omega
  have hn : |y+2*w| < |y| := by rw [abs_of_nonneg hy,abs_of_pos (show 0<y by omega)]; omega
  simp only [Down,move,N,weight,neg_sq,abs_neg]
  exact ⟨mul_nonneg hx.le hy,by linarith only [shrink hm,shrink hn],by omega⟩

lemma downF (hx : z < x) (hy : x ≤ y) (hz : -w ≤ z) (hw : y+2*w < 0) :
    Down ⟨x,y,z,w,t⟩ .f := by
  have hm : |y+2*w| < |x| := by rw [abs_of_pos (show 0<x by omega),abs_lt]; omega
  have hn : |x+2*w| < |y| := by rw [abs_of_pos (show 0<y by omega),abs_lt]; omega
  have hl : |x+y-z+2*w| < |z| := by rw [abs_of_pos (show 0<z by omega),abs_lt]; omega
  simp only [Down,move,N,weight,neg_sq,abs_neg]
  exact ⟨mul_nonneg_of_nonpos_of_nonpos hw.le (by omega),
    by linarith only [shrink hm,shrink hn,shrink hl],by omega⟩

lemma negW (hx : 0 ≤ x) (hy : x ≤ y) (hz : -w ≤ z) (hw : w < 0)
    (he : x*y+2*z*w=t^2) (ht : 0 ≤ t) : ∃ i, Down ⟨x,y,z,w,t⟩ i := by
  have hpos : 0<z := by omega
  have hpos' : 0<x := by
    by_contra! h
    rw [show x=0 by omega] at he
    nlinarith [mul_neg_of_pos_of_neg hpos hw]
  rcases lt_or_ge x (2*t) with hh|hh
  · exact ⟨.a,downA hx hy (mul_neg_of_pos_of_neg hpos hw).le he hh⟩
  rcases le_or_gt 0 (y+2*w) with hm|hm
  · have h : x<2*z := by
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left hy hx]
    exact ⟨.c,downC hpos' h hw hm⟩
  have h : z<x := by
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg hpos hm,mul_le_mul_of_nonneg_right h (hx.trans hy)]
  exact ⟨.f,downF h hy hz hm⟩

end FourSquareRefinement.Path
