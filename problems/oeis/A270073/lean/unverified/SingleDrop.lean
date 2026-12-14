import Moves3
namespace FourSquareRefinement.Path
open Point

variable {x y z w t : ℤ}

lemma shrink {x y : ℤ} (h : |x| < |y|) : x^2 < y^2 := by
  rw [← sq_abs x,← sq_abs y]
  gcongr

lemma downA (hx : 0 ≤ x) (hy : x ≤ y) (hw : z*w ≤ 0)
    (he : x*y+2*z*w=t^2) (ht : x < 2*t) : Down ⟨x,y,z,w,t⟩ .a := by
  have h : 0 ≤ y+x-2*t := by
    by_contra! hf
    nlinarith [sq_nonneg (x-y)]
  have hm : |y+x-2*t| < |y| := by rw [abs_of_nonneg h,abs_of_nonneg (by omega : 0≤y)]; omega
  simp only [Down,move,N,weight]
  exact ⟨mul_nonneg hx h,by linarith only [shrink hm],by omega⟩

lemma downB (hx : 0 ≤ x) (hy : x ≤ y) (ht : w<t) (hu : t<z+w) :
    Down ⟨x,y,z,w,t⟩ .b := by
  have hm : |z+2*w-2*t| < |z| := by rw [abs_of_pos (show 0<z by omega),abs_lt]; omega
  simp only [Down,move,N,weight]
  exact ⟨mul_nonneg hx (hx.trans hy),by linarith only [shrink hm],by omega⟩

lemma downD (hy : 0 < y) (hz : y ≤ z) : Down ⟨0,y,z,0,t⟩ .d := by
  have hm : |y-z| < |z| := by rw [abs_of_pos (show 0<z by omega),abs_lt]; omega
  simp only [Down,move,N,weight,mul_zero,add_zero,neg_zero,zero_mul]
  exact ⟨le_rfl,by linarith only [shrink hm],by omega⟩

lemma downG (hz : 0 < z) (hy : z < y) : Down ⟨0,y,z,0,t⟩ .g := by
  have hm : |y-2*z| < |y| := by rw [abs_of_pos (show 0<y by omega),abs_lt]; omega
  simp only [Down,move,N,weight,neg_zero,zero_mul,sub_zero,neg_sq,abs_neg]
  exact ⟨le_rfl,by linarith only [shrink hm],by omega⟩

end FourSquareRefinement.Path
