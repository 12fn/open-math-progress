import ShortSpan5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}
namespace Setup
variable (h : Setup p m a)
include h

lemma different (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v) :
    area u v≠0 := by
  intro he
  have hq := cone_comb (h.exact_cone hu) (h.exact_cone hv) (h.pair hu hv) v.left (-u.left)
  have hn := zeroNorm hq (by unfold left comb;dsimp;ring) (by
    unfold area left right at he
    unfold right left comb
    dsimp
    linear_combination -he)
  have ht := diff_pos (h.exact_cone hu) (h.exact_cone hv) (h.pair hu hv) hne
  have hh := mul_pos (mul_pos (h.left_pos hu) (h.left_pos hv)) ht
  have hm := mul_nonneg (sq_nonneg (u.left-v.left)) hu.pos.le
  rw [norm_comb, h.exact_norm hv, ← h.exact_norm hu] at hn
  rw [norm_comb, h.exact_norm hv, ← h.exact_norm hu] at hh
  linarith only [hn,hh,hm]

lemma least_plus (hr : ray p a u) (hq : u.Q=0) (hx : 0≤u.x) (hy : 0≤u.y)
    (hl : 0<u.left) : (p:ℤ)*m≤u.N :=
  h.least_norm hr hq (mul_nonneg hx hy) (pos_norm hl)

lemma range_norm (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v) :
    (p:ℤ)*m<(u.comb v 1 1).N ∧ (u.comb v 1 1).N<4*((p:ℤ)*m) := by
  have h₁ := h.exact_cone hu
  have h₂ := h.exact_cone hv
  have h₃ := h.pair hu hv
  have h₄ := h.exact_norm hu
  have h₅ := h.exact_norm hv
  have ht := diff_pos h₁ h₂ h₃ hne
  have hl : 0<(u.comb v 1 1).left := by
    have hu' := h.left_pos hu
    have hv' := h.left_pos hv
    simp only [left,comb] at *
    linarith
  have hh := h.least_plus (ray_turn hu.line hv.line 1 1) (cone_comb h₁ h₂ h₃ _ _)
    (by simp [comb,add_nonneg hu.sx hv.sx]) (by simp [comb,add_nonneg hu.sy hv.sy]) hl
  have hn := no_angle (h₄ ▸ hu.pos) h₄ h₅ h₁ h₂ h₃
  rw [norm_comb] at ht hh ⊢
  exact ⟨lt_of_le_of_ne hh (fun he => hn (by linarith)),by linarith⟩

end Setup
end FourSquareRefinement.Shortest
