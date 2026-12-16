import DTotal2
open Real OMA.S_oeis_a259899
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds Chords
variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma state_of_small {n h : ℕ} (hn : 10^6 ≤ n) (hr : 0 < residual (K^2) n h)
    (hu : scaled (K^2) n h ≤ 1) : State (K^2) n h := by
  have hp := width_pos n
  have hw := scale_bounds hk hm
  have hq := shift_range hk hm
  have hs : residual (K^2) n h < K^2 := by
    unfold scaled width at hu
    linarith only [hu,hw.1,hr,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr.le]
  have hb : n+1 = boundary (K^2) (shiftQ (K^2)) h := by
    have h₁ : ¬ boundary (K^2) (shiftQ (K^2)) h ≤ n := by
      rw [boundary_le (sq_pos_of_pos hk)]
      unfold residual at hr
      linarith
    have h₂ : boundary (K^2) (shiftQ (K^2)) h ≤ n+1 := by
      rw [boundary_le (sq_pos_of_pos hk),Nat.cast_succ]
      unfold residual at hs
      linarith
    omega
  have hh : 100 < h := by
    by_contra! h'
    have hh' : (h:ℝ) ≤ 100 := by exact_mod_cast h'
    have h₁ : (10:ℝ)^6 ≤ n := by exact_mod_cast hn
    unfold residual at hr
    nlinarith only [h₁,hr,hq.1,mul_le_mul_of_nonneg_right hw.1 (Nat.cast_nonneg (α := ℝ) n),
      pow_le_pow_left₀ (by positivity) (show (h:ℝ)+2 ≤ 102 by linarith) 2]
  have hg := before_boundary hk hm hh
  refine ⟨(switch_estimates hk hm hh (.inr hb)).1,?_,?_,by omega,by omega⟩
  · unfold bias0; rw [abs_le]; constructor <;> linarith
  · rwa [abs_of_pos (show 0 < scaled (K^2) n h from mul_pos hp hr)]

def up (s : ℝ) (n : ℕ) := residual s n (modalHeight n)
def downR (s : ℝ) (n : ℕ) := Gaps.R s n

lemma down_scaled {n : ℕ} (hn : 1 ≤ n) :
    width n * downR (K^2) n < 0.105 := by
  have hh := (Envelope.upper_residual hk hm hn).trans_lt Envelope.slope_bounds.2.2.1
  by_cases he : 0 < Gaps.R (K^2) n
  · unfold width downR
    linarith
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (width_pos _).le (le_of_not_gt he))
    (by norm_num)

lemma up_scaled {n : ℕ} (hn : 1 ≤ n) :
    0.08 < width n * up (K^2) n := by
  have hg := Threshold.edge_bounds.2.2.1.trans (Envelope.lower_residual hk hm hn)
  have hv : 0 < residual (K^2) n (modalHeight n) :=
    pos_of_mul_pos_right (lt_trans (by norm_num) hg) (by positivity)
  unfold width up
  linarith only [hg,hv,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hv.le]

end
end HeightSwitch.Uniform
