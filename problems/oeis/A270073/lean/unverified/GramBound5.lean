import GramNorm5
namespace FourSquareRefinement.Collision
open Point
variable {u v w : Point} {p m k d b j c : ℤ}

namespace Link
variable (h : Link p m k c v u w)
include h

lemma m_nonneg : 0 ≤ m := nonneg_of_mul_nonneg_right (h.vnorm ▸ norm_nonneg v : 0≤p*m) h.pos

lemma k_nonneg : 0 ≤ k := nonneg_of_mul_nonneg_right (h.unorm ▸ norm_nonneg u : 0≤p*k) h.pos

lemma cross_bound (hu : u.t^2≤u.N) :
    -(gram m c v w*err c p v w*v.polar w) ≤ 8*m*k^2 := by
  have hm := h.m_nonneg
  have hk := h.k_nonneg
  have he := mul_le_mul (mul_le_mul h.dot_le (h.j_bound hu) (sq_nonneg _) (by positivity))
    (h.b_bound hu) (sq_nonneg _) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  linear_combination he

lemma refl_bound (hu : u.t^2≤u.N) : p*(refl v w).N ≤ 36*m*k^2 := by
  rw [h.refl_norm]
  linarith only [mul_le_mul_of_nonneg_left (h.j_bound hu) h.m_nonneg,
    mul_le_mul_of_nonneg_left (h.b_bound hu) h.k_nonneg,h.cross_bound hu]

theorem refl_zero (hu : u.t^2≤u.N) (hl : 36*m*k^2<p) :
    refl v w=⟨0,0,0,0,0⟩ := by
  have hh : (refl v w).N<1 :=
    lt_of_mul_lt_mul_left (by rw [mul_one]; exact (h.refl_bound hu).trans_lt hl) h.pos.le
  exact vanishing (by have := norm_nonneg (refl v w); omega) h.refl_cone

end Link
end FourSquareRefinement.Collision
