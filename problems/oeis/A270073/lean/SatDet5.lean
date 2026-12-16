import SatUnit5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}
namespace Setup
variable (h : Setup p m a)
include h

theorem exact_det (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v)
    {f : Spin} {l e : ℤ} (he : v=u.comb w l p)
    (hf : Clifford.NormPlane u w f e) (hb : u.delta w<(p:ℤ)^2) :
    u.delta w=f.K := by
  obtain ⟨b,b',A,B,C,D,hb',h₁,h₂⟩ := fixed_pair hf.holds hf.normalized
  have hh : u.delta w=(A*D-B*C)^2*f.K := by
    change u.disc w=_
    rw [h₁,h₂,detRule,hb']
  have hd : 0<u.delta w := by rw [hf.det];exact mul_pos hf.positive (sq_pos_of_ne_zero hf.nonzero)
  have ht : A*D-B*C≠0 := by intro h;rw [hh,h] at hd;norm_num at hd
  have hs : (A*D-B*C)^2<(p:ℤ)^2 := by
    apply lt_of_le_of_lt _ hb
    rw [hh]
    exact le_mul_of_one_le_right (sq_nonneg _) hf.positive
  rw [h₂] at he
  rw [hh,h.det_unit hu hv hne h₁ he ht hs,one_mul]

lemma abs_dot (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v) :
    (u.dot v)^2<((p:ℤ)*m)^2 := by
  obtain ⟨h₁,h₂⟩ := h.range_norm hu hv hne
  rw [norm_comb,h.exact_norm hu,h.exact_norm hv] at h₁ h₂
  nlinarith only [mul_pos (by linarith : 0<(p:ℤ)*m-u.dot v)
    (by have := hu.pos;rw [h.exact_norm hu] at this;linarith : 0<(p:ℤ)*m+u.dot v)]

end Setup
end FourSquareRefinement.Shortest
