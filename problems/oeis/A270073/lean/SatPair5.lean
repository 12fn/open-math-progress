import SatDet5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}
namespace Setup
variable (h : Setup p m a)
include h

theorem double (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v) :
    ∃ (w : Point) (f : Spin) (d l : ℤ),
      v=u.comb w l p ∧ u.dot v=(p:ℤ)*d ∧ Clifford.NormPlane u w f 1 ∧
      f.K=(m:ℤ)^2-d^2 := by
  have hp : 0<(p:ℤ) := by exact_mod_cast h.prime.pos
  have hm : (m:ℤ)<p := by exact_mod_cast small_lt h.small
  have hs : u.N<(p:ℤ)^2 := by
    rw [h.exact_norm hu,sq]
    exact mul_lt_mul_of_pos_left hm hp
  obtain ⟨l,w,he⟩ := ray_trans (ray_reverse h.prime hu.line hu.pos hs) hv.line
  have hh : Link p m m l u v w := ⟨hp,h.exact_norm hu,h.exact_norm hv,h.exact_cone hu,he⟩
  have ht : u.polar w=0 := by
    have := h.pair hu hv
    rw [hh.b_eq] at this
    exact (mul_eq_zero.mp this).resolve_left hp.ne'
  have hw : w.Q=0 := by
    have := h.exact_cone hv
    rw [he,cone_expand,h.exact_cone hu,ht] at this
    simpa [h.prime.ne_zero] using this
  have hd : Link.gram m l u w ^2<(m:ℤ)^2 := by
    have := h.abs_dot hu hv hne
    rw [hh.dot_eq,mul_pow,mul_pow] at this
    exact lt_of_mul_lt_mul_left this (sq_nonneg _)
  have hl : 0<u.delta w := by rw [hh.det,← sq];omega
  obtain ⟨f,e,hf⟩ := Clifford.plane (h.exact_cone hu) hw ht hl
  have hd' := h.exact_det hu hv hne he hf (by rw [hh.det];nlinarith)
  exact ⟨w,f,_,l,he,hh.dot_eq,{hf with det := by simpa using hd', nonzero := by decide},
    by rw [← hd',hh.det,← sq]⟩

end Setup
end FourSquareRefinement.Shortest
