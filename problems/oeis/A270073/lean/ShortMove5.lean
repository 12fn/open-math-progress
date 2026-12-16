import ShortArea5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}

lemma move {c : ℤ} (he : u.comb v i j=w.comb w c 0) (r s t : ℤ) :
    u.comb v (c*r+t*i) (c*s+t*j)=
    (Point.triple u v w r s t).comb (Point.triple u v w r s t) c 0 := by
  simp only [comb,Point.mk.injEq,zero_mul,add_zero] at he
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he
  simp only [Point.triple,comb,Point.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination t*h₁
  · linear_combination t*h₂
  · linear_combination t*h₃
  · linear_combination t*h₄
  linear_combination t*h₅

namespace Setup
variable (h : Setup p m a)
include h

lemma scaled (hu : Near p m a u) (hv : Near p m a v)
    (hr : ray p a b) (hq : b.Q=0) {c : ℤ} (hc : 0<c)
    (he : u.comb v i j=b.comb b c 0)
    (hi : 0≤ i) (hj : 0≤j) (hs : 0< i+j) :
    c^2*((p:ℤ)*m)≤energy ((p:ℤ)*m) (u.comb v 1 1).N i j := by
  have hb : 0≤b.x ∧ 0≤b.y ∧ 0<b.left := by
    have hh := congrArg left he
    simp only [comb,Point.mk.injEq,zero_mul,add_zero] at he
    have hl : i*u.left+j*v.left=c*b.left := by
      simp only [left,comb] at hh ⊢;linarith only [hh]
    refine ⟨nonneg_of_mul_nonneg_right ?_ hc,nonneg_of_mul_nonneg_right ?_ hc,
      pos_of_mul_pos_right ?_ hc.le⟩
    · rw [← he.1];exact add_nonneg (mul_nonneg hi hu.sx) (mul_nonneg hj hv.sx)
    · rw [← he.2.1];exact add_nonneg (mul_nonneg hi hu.sy) (mul_nonneg hj hv.sy)
    rw [← hl]
    nlinarith [h.left_pos hu,h.left_pos hv]
  have hn := h.least_plus hr hq hb.1 hb.2.1 hb.2.2
  rw [← energy_norm (h.exact_norm hu) (h.exact_norm hv),he,norm_comb]
  nlinarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg c)]

lemma step (hu : Near p m a u) (hv : Near p m a v) (hw : Near p m a w)
    {c : ℤ} (hc : 0<c) (he : u.comb v i j=w.comb w c 0) (r s t : ℤ)
    (hi : 0≤c*r+t*i) (hj : 0≤c*s+t*j) (hs : 0<c*r+t*i+(c*s+t*j)) :
    c^2*((p:ℤ)*m)≤energy ((p:ℤ)*m) (u.comb v 1 1).N (c*r+t*i) (c*s+t*j) := by
  have hq := cone_comb (h.exact_cone hu) (h.exact_cone hv) (h.pair hu hv) r s
  have ho : (u.comb v r s).polar w=0 := by rw [polarLeft,h.pair hu hw,h.pair hv hw];ring
  exact h.scaled hu hv (ray_turn (ray_turn hu.line hv.line r s) hw.line 1 t)
    (cone_comb hq (h.exact_cone hw) ho _ _) hc (move he r s t) hi hj hs
end Setup

end FourSquareRefinement.Shortest
