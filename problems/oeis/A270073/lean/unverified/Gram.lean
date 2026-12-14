import Orthogonal
namespace FourSquareRefinement.Spin
open Point Matrix

def line (p : Point) : Fin 5 → ℤ := ![p.x,p.y,p.z,p.w,p.t]
def dualLine (p : Point) : Fin 5 → ℤ := ![p.y,p.x,2*p.w,2*p.z,-2*p.t]

def rows (p q r : Point) : Matrix (Fin 3) (Fin 5) ℤ := Matrix.of ![line p,line q,line r]
def cols (p q r : Point) : Matrix (Fin 5) (Fin 3) ℤ :=
  (Matrix.of ![dualLine p,dualLine q,dualLine r])ᵀ

lemma polarMatrix (p q r x y z : Point) :
    rows p q r * cols x y z =
    !![p.polar x,p.polar y,p.polar z;q.polar x,q.polar y,q.polar z;r.polar x,r.polar y,r.polar z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_five,rows,cols,line,dualLine,polar] <;> ring

lemma rankBlocks (p q r x y z : Point) (hz : rows x y z * cols p q r = 0) :
    (rows p q r * cols p q r).det * (rows x y z * cols x y z).det=0 := by
  rw [← det_fromBlocks_zero₂₁ _ (rows p q r * cols x y z),← hz,← fromRows_mul_fromCols]
  by_contra h
  have hu := rank_of_det_ne_zero h
  have ht := rank_mul_le ((rows p q r).fromRows (rows x y z)) ((cols p q r).fromCols (cols x y z))
  have hs := (le_min_iff.mp ht).1.trans (rank_le_card_width _)
  rw [hu] at hs
  norm_num at hs

lemma nullGram {p q r : Point} (hp : p.Q=0) (hq : q.Q=0) (hr : r.Q=0) :
    (rows p q r * cols p q r).det = volume p q r := by
  rw [polarMatrix,det_fin_three]
  simp [volume,diagonal,hp,hq,hr,polarSwap r p,polarSwap q p,polarSwap r q]
  ring

lemma specialGram {v y z : Point} (hv : v.Q=0) (hy : v.polar y=0) :
    (rows v y z * cols v y z).det = -(v.polar z)^2*(y.polar y) := by
  rw [polarMatrix,det_fin_three]
  simp [diagonal v,hv,hy,polarSwap y v,polarSwap z v]
  ring

end FourSquareRefinement.Spin
