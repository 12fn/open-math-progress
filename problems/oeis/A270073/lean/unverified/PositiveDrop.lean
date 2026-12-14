import SingleDrop
namespace FourSquareRefinement.Path
open Point

variable {x y z w t : ℤ}

lemma downE (hx : 0 ≤ x) (hy : x ≤ y) (hz : w ≤ z) (hw : 0 < w)
    (he : x*y+2*z*w=t^2) (ht : z+w ≤ t) :
    Down ⟨x,y,z,w,t⟩ .e := by
  have hb : z^2+w^2 ≤ x*y := by nlinarith
  have hp : 0 < x := by
    by_contra! h
    have he' : x=0 := by omega
    rw [he',zero_mul] at hb
    nlinarith
  have hl : 2*z ≤ x+y := by
    by_contra! h
    nlinarith [sq_nonneg (x-y),sq_nonneg w]
  have hu : 2*t ≤ x+y+2*w := by
    by_contra! h
    nlinarith [sq_nonneg (x-y),mul_nonneg (sub_nonneg.mpr hl) hw.le]
  have hh : x<t := by
    by_contra! h
    nlinarith [mul_pos (show 0<z by omega) hw]
  let d := 2*t-x-2*w
  have hd : 0 < d := by unfold d; omega
  have hd' : x-2*z < d := by unfold d; omega
  have hd'' : d ≤ y := by unfold d; omega
  have hn : (y-d)^2+(x-z)^2 < y^2+z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show x ≤ y+(y-d) by omega) hd.le,
      mul_lt_mul_of_pos_left hd' hp]
  simp only [Down,move,N,weight,abs_neg,neg_sq]
  rw [show y+x+2*w-2*t=y-d by unfold d; ring]
  have hW : |x-z| < z+d := by rw [abs_lt]; omega
  rw [abs_of_nonneg (sub_nonneg.mpr hd''),abs_of_nonneg (hx.trans hy),abs_of_pos (show 0<z by omega)]
  exact ⟨mul_nonneg hx (by omega),by linarith only [hn],by omega⟩

lemma nonnegW (hx : 0 ≤ x) (hy : x ≤ y) (hz : w ≤ z) (hw : 0 < w)
    (he : x*y+2*z*w=t^2) (ht : 0 ≤ t) : ∃ i, Down ⟨x,y,z,w,t⟩ i := by
  have hh : w<t := by
    by_contra! h
    nlinarith [mul_nonneg hx (hx.trans hy)]
  rcases lt_or_ge t (z+w) with hu|hu
  · exact ⟨.b,downB hx hy hh hu⟩
  exact ⟨.e,downE hx hy hz hw he hu⟩

end FourSquareRefinement.Path
