import DCommon
open Real OMA.S_oeis_a259899
namespace HeightSwitch.Uniform
noncomputable section
open Chords
variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma violated {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    Gaps.Bad (K^2) i ∧ 0 < up (K^2) j := by
  have hg := up_scaled hk hm hj
  have hu : 0 < up (K^2) j := pos_of_mul_pos_right (lt_trans (by norm_num) hg) (width_pos _).le
  have hw : 0 < Gaps.R (K^2) i := hu.trans_le h
  rw [← low_eq] at hw
  refine ⟨⟨hi,fun hp => ?_⟩,hu⟩
  linarith only [(low_test hk hm hi).mp ((Local.pass_iff hi _).mp hp),hw]

omit hk hm in
lemma up_eq (s : ℝ) (j : ℕ) :
    up s j = (high j:ℝ)-s*j-shiftQ s := by rw [high_cast]; rfl

lemma nonlocal {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j ∨ j+RowGap.T < i := by
  obtain ⟨hv,hp⟩ := violated hk hm hi hj h
  have hu : (RowGap.T:ℝ)*downR (K^2) i < 0.105 := (RowGap.small hk hm hv).2
  have ht : 0 < (RowGap.T:ℝ) := by unfold RowGap.T; positivity
  have hy : 0 < RowGap.T * up (K^2) j := mul_pos ht hp
  have hh := mul_le_mul_of_nonneg_left h ht.le
  rw [up_eq] at h hy hh
  unfold downR at hu hh h
  rw [← low_eq] at hu hh h
  by_contra! hc
  rcases lt_trichotomy i j with h₁|rfl|h₁
  · have ha := RowGap.lower_bound hk hm (show 0 < j-i by omega) (by omega) ((high j:ℤ)-low i)
    rw [Nat.cast_sub h₁.le,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      abs_of_nonneg (by linarith only [h])] at ha
    linarith only [ha,hu,hy]
  · have hl : low i < high i := Nat.pow_lt_pow_left (by omega) (by decide)
    linarith only [h,show (low i:ℝ) < high i by exact_mod_cast hl]
  · have ha := RowGap.lower_bound hk hm (show 0 < i-j by omega) (by omega) ((low i:ℤ)-high j)
    rw [Nat.cast_sub h₁.le,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      abs_of_nonpos (by linarith only [h])] at ha
    linarith only [ha,hu,hy]

lemma directed {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j := by
  rcases nonlocal hk hm hi hj h with h₁|h₁
  · exact h₁
  have hij : width j + RowGap.T < width i := by
    have h' : (j:ℝ)+RowGap.T < i := by exact_mod_cast h₁
    unfold width; linarith
  have ht : 0 < (RowGap.T:ℝ) := by unfold RowGap.T; positivity
  have hw := width_pos j
  have hp := width_pos i
  have hg := up_scaled hk hm hj
  have hh := overlap hk hm hi hj
  have h₂ : C / width i ≤ C / width j := div_le_div_of_nonneg_left cpos.le hw (by linarith)
  have h₃ : (width i-width j)*up (K^2) j ≤ 2*C/width j := by
    rw [mul_div_assoc]
    linarith only [h₂,hh,mul_le_mul_of_nonneg_left h hp.le]
  rw [le_div_iff₀ hw] at h₃
  have h₄ : (RowGap.T:ℝ)*0.08 < (width i-width j)*(width j*up (K^2) j) :=
    mul_lt_mul_of_pos_left hg ht |>.trans
      (mul_lt_mul_of_pos_right (by linarith) (by linarith))
  have h₅ : 2*C < (RowGap.T:ℝ)*0.08 := by norm_num [RowGap.T,C]
  linarith only [h₃,h₄,h₅]

theorem backwards {i j : ℕ} (hj : 1 ≤ j) (he : j ≤ i+10^4096) (hi : 1 ≤ i) :
    downR (K^2) i < up (K^2) j := by
  by_contra! h
  rw [show (10:ℕ)^4096 = RowGap.T by unfold RowGap.T; rw [← pow_mul]] at he
  exact (directed hk hm hi hj h).not_ge he

end
end HeightSwitch.Uniform
