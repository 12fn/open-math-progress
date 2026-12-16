import Cross
open OMA.S_oeis_a259899
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation _root_.HeightSwitch.Uniform
variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma lengths {J : ℕ} (h : 3 ≤ J) :
    (J:ℝ)^2 ≤ width (first J)*K^2 ∧ width (first J)*K^2 ≤ (J:ℝ)^2+10 := by
  obtain ⟨hs,ht⟩ := scale_refined hk hm
  obtain ⟨hq,hq'⟩ := shift_range hk hm
  obtain ⟨hl,hu⟩ := first_bounds hk hm h
  rw [sub_le_iff_le_add,x,div_le_iff₀ (sq_pos_of_pos hk)] at hl
  rw [← sub_lt_iff_lt_add,x,lt_div_iff₀ (sq_pos_of_pos hk)] at hu
  unfold width
  constructor <;> linarith

lemma right_positive {J : ℕ} (h : 3 ≤ J) : 0 < r (K^2) J + 1 := by
  unfold r
  linarith only [(first_bounds hk hm h).2]

lemma left_small {J : ℕ} (h : 3 ≤ J) : (J:ℝ)^2*r (K^2) J < 0.105 := by
  by_cases he : 0 ≤ r (K^2) J
  · have ha := first_pos h
    have hh := (ends (sq_pos_of_pos hk) h).1
    linarith only [mul_le_mul_of_nonneg_left hh (width_pos (first J)).le,
      mul_le_mul_of_nonneg_right (lengths hk hm h).1 he,down_scaled hk hm (by omega : 1 ≤ first J)]
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (J:ℝ)) (le_of_not_ge he)).trans_lt (by norm_num)

def eps (L : ℝ) := 100*Uniform.C/L^2

lemma transport {J L : ℕ} (h : 3 ≤ L) (hj : L ≤ J) {c : ℝ} (hc : Common (K^2) c) :
    (J:ℝ)^2*r (K^2) J ≤ c+eps L ∧ c-eps L ≤ (J:ℝ)^2*(r (K^2) J + 1) := by
  have hp : (3:ℝ) ≤ L := by exact_mod_cast h
  have hp' : (0:ℝ) < L := by linarith
  have hv : (L:ℝ)^2 ≤ (J:ℝ)^2 := by gcongr
  have hh := h.trans hj
  have hi := first_pos hh
  have hm₁ := width_pos (first J)
  have hm₂ := width_pos (first J-1)
  have h₁ := lengths hk hm hh
  have h₂ : width (first J-1) = width (first J)-1 := by
    unfold width
    rw [Nat.cast_sub (by omega : 1 ≤ first J)]
    push_cast; ring
  have h₃ : (L:ℝ)^2 ≤ 6*width (first J-1) := by
    nlinarith only [h₁.1,h₂,hv,show (9:ℝ) ≤ (L:ℝ)^2 by nlinarith,
      mul_le_mul_of_nonneg_left (scale_bounds hk hm).2 hm₁.le]
  have hf {m : ℝ} (hm' : 0 < m) (hu : width (first J-1) ≤ m) :
      Uniform.C/m ≤ 6*Uniform.C/(L:ℝ)^2 := by
    rw [div_le_div_iff₀ hm' (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show (L:ℝ)^2 ≤ 6*m by linarith) cpos.le]
  have ht : 6*Uniform.C/(L:ℝ)^2 ≤ eps L := by
    unfold eps; gcongr; all_goals try linarith only [cpos]
  obtain ⟨hx,hy⟩ := ends (sq_pos_of_pos hk) hh
  constructor
  · by_cases hr : 0 ≤ r (K^2) J
    · linarith only [ht,hf hm₁ (by linarith),mul_le_mul_of_nonneg_left hx hm₁.le,
        mul_le_mul_of_nonneg_right h₁.1 hr,(hc.2.2 (first J) (by omega)).1]
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hr)).trans
        (by have := cpos; have hc' := hc.1; unfold eps; have : 0 ≤ c := (by linarith); positivity)
  · by_contra! hh'
    have hs : 0 < eps L := by unfold eps; have := cpos; positivity
    have hr := right_positive hk hm hh
    have hu : (r (K^2) J + 1) ≤ 1/(L:ℝ)^2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hh',hc.2.1,hs,mul_le_mul_of_nonneg_right hv hr.le]
    have hb : width (first J-1)*K^2 ≤ (J:ℝ)^2+10 := by
      rw [h₂,sub_mul]
      linarith only [h₁.2,sq_nonneg K]
    have h₄ : 10*(r (K^2) J+1) + Uniform.C/width (first J-1) ≤ eps L := by
      have : 10*(1/(L:ℝ)^2) + 6*Uniform.C/(L:ℝ)^2 ≤ eps L := by
        unfold eps
        rw [← mul_div_assoc,← add_div]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        linarith only [big]
      linarith only [this,hu,hf hm₂ le_rfl]
    linarith only [mul_le_mul_of_nonneg_left hy hm₂.le,
      mul_le_mul_of_nonneg_right hb hr.le,h₄,hh',(hc.2.2 (first J-1) (by omega)).2]

end
end HeightSwitch.Four
