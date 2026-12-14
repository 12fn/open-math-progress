import GramDet3
namespace FourSquareRefinement.Blade
open Matrix

lemma firstRow (g : Spin → Spin → ℤ) (e d u v : Spin)
    (h1 : g e d=0) (h2 : g e u=0) (h3 : g e v=0) :
    (gramMat g ![e,d,u,v]).det = g e e *
      (g d d*g u u*g v v-g d d*g u v*g v u-g d u*g u d*g v v+
       g d u*g u v*g v d+g d v*g u d*g v u-g d v*g u u*g v d) := by
  rw [det_succ_row_zero,Fin.sum_univ_four]
  simp [gramMat,h1,h2,h3,det_fin_three,submatrix_apply]

lemma secondRow (g : Spin → Spin → ℤ) (e d u v : Spin)
    (h1 : g d d=0) (h2 : g d u=0) (h3 : g d v=0) (h4 : g u d=0) (h5 : g v d=0)
    (h6 : g u v=0) :
    (gramMat g ![e,d,u,v]).det = -g d e*g e d*g u u*g v v := by
  rw [det_succ_row _ 1,Fin.sum_univ_four]
  have hx : (1 : Fin 4).succAbove 0=0 := by decide
  have hy : (1 : Fin 4).succAbove 1=2 := by decide
  have hz : (1 : Fin 4).succAbove 2=3 := by decide
  simp [gramMat,hx,hy,hz,h1,h2,h3,h4,h5,h6,det_fin_three,submatrix_apply]
  ring

end FourSquareRefinement.Blade
