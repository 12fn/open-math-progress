import ShortMove5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}
namespace Setup
variable (h : Setup p m a)
include h

lemma triangle (hu : Near p m a u) (hv : Near p m a v) (hw : Near p m a w)
    (hne : u≠v) {c : ℤ} (hi : 0< i) (hj : 0<j) (hc : 0<c)
    (he : u.comb v i j=w.comb w c 0) : False := by
  have h₁ := congrArg N he
  rw [energy_norm (h.exact_norm hu) (h.exact_norm hv),norm_comb w w,h.exact_norm hw] at h₁
  simp only [mul_zero,zero_mul,add_zero,zero_pow (by decide : 2≠0)] at h₁
  obtain ⟨hl,hr⟩ := h.range_norm hu hv hne
  have h₂ := h.step hu hv hw hc he
  rcases energy_lt (by rw [← h.exact_norm hu];exact hu.pos) hl hr hi hj hc h₁ with
    ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb,hd⟩
  · have ht := h₂ (-1) 0 1 (by linarith) (by linarith) (by linarith)
    rw [show c*(-1)+1*i=i-c by ring,show c*0+1*j=j by ring] at ht
    exact hb.not_ge ht
  · have ht := h₂ 0 (-1) 1 (by linarith) (by linarith) (by linarith)
    rw [show c*0+1*i=i by ring,show c*(-1)+1*j=j-c by ring] at ht
    exact hb.not_ge ht
  have ht := h₂ 1 1 (-1) (by linarith) (by linarith) (by linarith)
  rw [show c*1+ -1*i=c-i by ring,show c*1+ -1*j=c-j by ring] at ht
  exact hd.not_ge ht

lemma ordered (hu : Near p m a u) (hw : Near p m a w) (hv : Near p m a v)
    (huv : 0<area u v) (huw : 0<area u w) (hwv : 0<area w v) : False := by
  have hn : u≠v := by intro he;rw [he,area] at huv;linarith
  exact h.triangle hu hv hw hn hwv huw huv (span_identity
    (h.exact_cone hu) (h.exact_cone hv) (h.exact_cone hw) (h.pair hu hv)
    (h.pair hu hw) (h.pair hv hw))

end Setup
end FourSquareRefinement.Shortest
