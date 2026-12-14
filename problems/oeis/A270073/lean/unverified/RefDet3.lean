import Ref3
namespace FourSquareRefinement.Blade
open Matrix
variable {b : Bool} {d p : Spin}

lemma refDet (hd : metric b d d=0) (hp : metric b d p=0) (e : Spin) :
    (rows ![e,d,refV b d,p]).det = -metric b e d*(d.b*p.d-d.d*p.b) := by
  rw [det_succ_row_zero,Fin.sum_univ_four]
  have h1 : (1 : Fin 4).succAbove 0=0 := by decide
  have h2 : (1 : Fin 4).succAbove 1=2 := by decide
  have h3 : (1 : Fin 4).succAbove 2=3 := by decide
  have h4 : (2 : Fin 4).succAbove 0=0 := by decide
  have h5 : (2 : Fin 4).succAbove 1=1 := by decide
  have h6 : (2 : Fin 4).succAbove 2=3 := by decide
  have h7 : (3 : Fin 4).succAbove 0=0 := by decide
  have h8 : (3 : Fin 4).succAbove 1=1 := by decide
  have h9 : (3 : Fin 4).succAbove 2=2 := by decide
  simp [rows,listV,refV,det_fin_three,submatrix_apply,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  unfold metric at *
  linear_combination (e.b*p.d-e.d*p.b)*hd+(e.d*d.b-e.b*d.d)*hp

end FourSquareRefinement.Blade
