import DJet
open Real
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds

def base (a : ℝ) := 32*a^2
def bArg (a r w : ℝ) := a^2*w + r^2
def tArg (a r w : ℝ) := 4*(a^2*w)*r^2
def central (a r s w : ℝ) := center (a^2*s) (bArg a r w) (4*(a^2*s)*r^2) (tArg a r w)

lemma base_bound {a : ℝ} (ha : 1 ≤ a) : 32 ≤ base a := by unfold base; nlinarith

lemma assemble {B x z b b' D T T' e : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hu : x*B^21 ≤ 1) : Precise z b D T x e (center z b' D T') (x*B^114) := by
  have hfix {u : ℝ} (h : |u| ≤ 3) : Grade B x 1 u u :=
    Grade.fixed hz.base hx.pos (by rw [pow_one]; linarith only [h,hz.base])
  intro i j k hi hj hk
  have h := eval_grade hz hb hD hT hx he (hfix hi) (hfix hj) (hfix hk)
  dsimp only at h ⊢
  rw [origin] at h
  have h₁ := h.1.gap
  have h₂ := h.2.1.gap
  dsimp only at h₁ h₂
  rw [sub_zero] at h₁ h₂
  exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith only [hz.base] : 1 ≤ B) (by decide : 10 ≤ 21)) hx.pos).trans hu),
    (le_abs_self _).trans (h₂.trans hu),h.2.2.gap⟩

lemma inputs {a r s w W m e : ℝ}
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hs : 2 ≤ s) (hs' : s ≤ 3)
    (hw : |w| ≤ 8) (hW : |W| ≤ 8) (hd : |w-W| ≤ m⁻¹)
    (hm : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    Precise (a^2*s) (bArg a r w) (4*(a^2*s)*r^2) (tArg a r w) m⁻¹ e
      (central a r s W) (m⁻¹*(base a)^114) := by
  have hB := base_bound ha
  have hB1 : 1 ≤ base a := by linarith
  have hm' : 2 ≤ m := by
    have h := pow_le_pow_right₀ hB1 (by decide : 1 ≤ 21)
    rw [pow_one] at h
    linarith only [hm,h,hB]
  have hp : 0 < m := by linarith
  have hx : 0 ≤ m⁻¹ := by positivity
  have hq : r^2 ≤ a^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h₂ : a^2*r^2 ≤ (a^2)^2 := by
    rw [pow_two (a^2)]
    gcongr
  have h₃ (v : ℝ) (hv : |v| ≤ 8) : 2*|bArg a r v| ≤ (base a)^1 := by
    unfold bArg base
    rw [pow_one]
    have h := abs_add_le (a^2*v) (r^2)
    rw [abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_nonneg (sq_nonneg r)] at h
    linarith only [h,hq,sq_nonneg a,mul_le_mul_of_nonneg_left hv (sq_nonneg a)]
  have h₄ (v : ℝ) (hv : |v| ≤ 8) : 2*|tArg a r v| ≤ (base a)^2 := by
    unfold tArg base
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_nonneg (sq_nonneg a),
      abs_of_nonneg (sq_nonneg r)]
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ a^2*r^2 by positivity),h₂,sq_nonneg (a^2)]
  apply assemble (b' := bArg a r W) (T' := tArg a r W)
  · apply Grade.fixed hB hx
    unfold base
    rw [pow_one,abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith : 0 ≤ s))]
    linarith only [mul_le_mul_of_nonneg_left hs' (sq_nonneg a),sq_nonneg a]
  · refine ⟨hB,hx,h₃ _ hw,h₃ _ hW,?_⟩
    unfold bArg base
    rw [pow_one, add_sub_add_right_eq_sub, ← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg a)]
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg a),mul_nonneg hx (sq_nonneg a)]
  · apply Grade.fixed hB hx
    unfold base
    rw [abs_of_nonneg (by have : 0 ≤ s := (by linarith); positivity : 0 ≤ 4*(a^2*s)*r^2)]
    linarith only [mul_le_mul_of_nonneg_left hs' (show 0 ≤ a^2*r^2 by positivity),h₂,sq_nonneg (a^2)]
  · refine ⟨hB,hx,h₄ _ hw,h₄ _ hW,?_⟩
    unfold tArg base
    rw [← sub_mul,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_nonneg (sq_nonneg a),abs_of_nonneg (sq_nonneg r)]
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ a^2*r^2 by positivity),
      mul_le_mul_of_nonneg_left h₂ hx,mul_nonneg hx (sq_nonneg (a^2))]
  · refine ⟨hB,hx,?_,by simp,by simp [abs_of_nonneg hx]⟩
    rw [pow_zero,abs_of_nonneg hx,← div_eq_mul_inv,div_le_iff₀ hp]
    linarith
  · apply Grade.fixed hB hx
    unfold base
    linarith only [he,show 0 ≤ a^8 by positivity]
  · rw [inv_mul_le_iff₀ hp, mul_one]
    exact hm

end
end HeightSwitch.Uniform
