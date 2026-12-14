import OrPick6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

def axis (u v : Point) := v.comb u u.N (-(u.dot v))
def along (u v : Point) (i j : ℤ) := u.N*i+u.dot v*j

lemma negative (hu : 0≤u.x*u.y) (hv : 0≤(axis u v).x*(axis u v).y) (hp : 0< u.N)
    (h : (u.comb v i j).x*(u.comb v i j).y<0) :
    along u v i j*j*(u.x*(axis u v).y+u.y*(axis u v).x)<0 := by
  have he := mul_neg_of_pos_of_neg (pow_pos hp 2) h
  have ht := mul_nonneg (sq_nonneg (along u v i j)) hu
  have hr := mul_nonneg (sq_nonneg j) hv
  simp only [along,axis,comb] at he ht hr ⊢
  linear_combination he+ht+hr

lemma successful {x y : ℤ} (hu : 0≤u.x*u.y) (hv : 0≤(axis u v).x*(axis u v).y) (hp : 0< u.N)
    (hs : along u v i j*y+along u v x y*j=0) :
    0≤(u.comb v i j).x*(u.comb v i j).y ∨ 0≤(u.comb v x y).x*(u.comb v x y).y := by
  by_contra! he
  let T := u.x*(axis u v).y+u.y*(axis u v).x
  have hi := negative hu hv hp he.1
  have hx := negative hu hv hp he.2
  have hl := mul_pos_of_neg_of_neg hi hx
  have hr : 0<(along u v i j*y*T)*(along u v x y*j*T) := by
    unfold T
    linear_combination hl
  have hh : along u v x y*j*T = -(along u v i j*y*T) := by linear_combination T*hs
  rw [hh,mul_neg,← sq] at hr
  exact not_lt.mpr (sq_nonneg _) (neg_pos.mp hr)

lemma along_norm (hd : u.N*v.N-(u.dot v)^2=K) (i j : ℤ) :
    u.N*(u.comb v i j).N=(along u v i j)^2+K*j^2 := by
  rw [norm_comb];unfold along
  linear_combination j^2*hd
end FourSquareRefinement.Oriented
