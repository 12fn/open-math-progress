import ShortEnergy5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}

def area (u v : Point) := u.left*v.right-u.right*v.left

lemma null_diff (hu : u.Q=0) (hv : v.Q=0) (h : u.polar v=0)
    (he : (u.comb v i j).N=0) : u.comb v i j=⟨0,0,0,0,0⟩ :=
  vanishing he (cone_comb hu hv h _ _)

lemma diff_pos (hu : u.Q=0) (hv : v.Q=0) (h : u.polar v=0) (hne : u≠v) :
    0<(u.comb v 1 (-1)).N := by
  refine lt_of_le_of_ne (norm_nonneg _) ?_
  intro he
  have hh := null_diff hu hv h he.symm
  cases u; cases v
  simp only [comb,Point.mk.injEq,one_mul,neg_one_mul,← sub_eq_add_neg,sub_eq_zero] at hh
  apply hne;simpa only [Point.mk.injEq] using hh

lemma pos_norm (hx : 0<u.left) : 0<u.N := by
  unfold left at hx
  unfold N
  nlinarith [sq_nonneg (u.x-u.y),sq_nonneg u.z,sq_nonneg u.w]

lemma span_identity (hu : u.Q=0) (hv : v.Q=0) (hw : w.Q=0)
    (huv : u.polar v=0) (huw : u.polar w=0) (hvw : v.polar w=0) :
    u.comb v (area w v) (area u w)=w.comb w (area u v) 0 := by
  have hh : (u.comb v (area w v) (area u w)).polar w=0 := by
    rw [polarLeft,huw,hvw];ring
  have hq := cone_comb (cone_comb hu hv huv (area w v) (area u w)) hw hh 1 (-area u v)
  have hn := zeroNorm hq (by
    change (triple u v w (area w v) (area u w) (-area u v)).left=0
    rw [tripleLeft];unfold area;ring)
    (by change (triple u v w (area w v) (area u w) (-area u v)).right=0
        rw [tripleRight];unfold area;ring)
  have ht := vanishing hn hq
  generalize u.comb v (area w v) (area u w)=z at ht ⊢
  cases z
  simp only [comb,Point.mk.injEq,one_mul,zero_mul,add_zero,neg_mul,← sub_eq_add_neg,
    sub_eq_zero] at ht ⊢
  exact ht

end FourSquareRefinement.Shortest
