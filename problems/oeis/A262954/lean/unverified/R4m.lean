import R4l
open OMA.S_oeis_a262954
namespace A262954

namespace LowFreq
open Finset Sift Bilinear MainWeight Wave
open Bands (window predict signed modSet)
open scoped Classical ComplexConjugate
noncomputable section
variable {n i j k d a h m r b p s K L A W H Z X Y q : ℕ}
variable {f g : ℕ → ℂ} {B : ℝ}

theorem steps_bound (hj : K ≤ j) : steps j K ≤ 2^(2*j+10) := by
  have h : j < 2^j := Nat.lt_two_pow_self
  have hm := Nat.mul_le_mul_right (2^j) (hj.trans h.le)
  rw [steps,two_mul,pow_add,pow_add]
  have hh : 2^j ≤ (2:ℕ)^j*2^j := Nat.le_mul_of_pos_right _ (by positivity)
  norm_num only [show (2:ℕ)^10=1024 by decide]
  omega

theorem shrinkQ_bound (hj : K ≤ j) : shrinkQ j K ≤ cutoff j^498 := by
  apply le_trans (Nat.mul_le_mul_left (shrink j K) (steps_bound hj))
  rw [shrink,cap,← pow_add,← pow_add,cutoff,← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (by have := Nat.lt_two_pow_self (n:=j); omega)

theorem width_large (hj : K ≤ j) (hm : m ≤ cutoff j^(4*s))
    (hp : 0 < m) (hh : cutoff j^(4*s+498) ≤ H) :
    0 < width H m j K := by
  rw [pow_add] at hh
  exact Nat.div_pos ((Nat.mul_le_mul hm (shrinkQ_bound hj)).trans hh)
    (Nat.mul_pos hp (shrinkQ_pos ..))

theorem width_cost (H m j K : ℕ) :
    steps j K * width H m j K * shrink j K * m ≤ H := by
  have he := Nat.div_mul_le_self H (m*shrinkQ j K)
  unfold width
  exact le_trans (le_of_eq (by unfold shrinkQ; ring)) he

theorem inside_eq (hr : r < m) (H j K : ℕ) :
    inside H m r j K + steps j K * width H m j K = len m H r := by
  have he := width_cost H m j K
  have hp := Nat.le_mul_of_pos_right (steps j K * width H m j K) (shrink_pos j K)
  have hu := (Nat.mul_le_mul_right _ hp).trans he
  rw [mul_comm _ m] at hu
  exact Nat.sub_add_cancel (len_lower (by omega) hu)

theorem length_bound (hr : r < m) (hh : m ≤ H) :
    (len m H r:ℝ) ≤ 2*(H/(m:ℝ)) := by
  have he := (abs_le.mp (SplitSieve.len_real (H:=H) (r:=r) (by omega : 0 < m))).2
  have hh' := (one_le_div (by exact_mod_cast (show 0 < m by omega) : (0:ℝ) < m)).mpr
    (by exact_mod_cast hh : (m:ℝ) ≤ H)
  linarith only [hh',he]


def allowance (H m j : ℕ) := (H/(m:ℝ))*(1/2^(240*j+130))

theorem allowance_nn (H m j : ℕ) : 0 ≤ allowance H m j := by unfold allowance; positivity

theorem allowance_small (H m j : ℕ) :
    H/(m:ℝ)*(Bands.small j:ℝ) = 64*allowance H m j := by
  unfold Bands.small allowance
  push_cast
  rw [show 240*j+130=240*j+124+6 by omega,pow_add]
  ring

theorem width_allow (hp : 0 < m) (H j K : ℕ) :
    (steps j K:ℝ) * width H m j K * cap K ≤ allowance H m j := by
  rw [allowance,div_mul_div_comm,mul_one,le_div_iff₀ (by positivity)]
  have he := width_cost H m j K
  unfold shrink at he
  have ht : (steps j K:ℝ) * width H m j K * (2^(240*j+130) * (cap K:ℝ)) * m ≤ H :=
    by exact_mod_cast he
  exact le_trans (le_of_eq (by ring)) ht

theorem cap_allow (hp : 0 < m) (hw : 0 < width H m j K) :
    (cap K:ℝ) ≤ allowance H m j := by
  apply le_trans _ (width_allow hp H j K)
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast
    (show 1 ≤ steps j K*width H m j K from Nat.mul_pos (steps_pos ..) hw))

theorem error_allow (hg : Fine K (cutoff j)) (hk : 8*n+1 ≤ (cutoff j)^K)
    (hy : Y ≤ (cutoff j)^K) (hm : smooth (cutoff j) m) (hr : r < m) (hh : m ≤ H)
    (hn : (2*H)^4 ≤ n) (X : ℕ) (hw : 0 < width H m j K) :
    ‖(diff n H m r (cutoff j) X Y:ℂ) -
      low n m r (cutoff j) X Y (width H m j K) (inside H m r j K) (steps j K)‖ ≤
      5*allowance H m j := by
  have hp : 0 < m := by omega
  apply le_trans (smooth_error hg hk hy hm hr hn X hw (inside_eq hr H j K))
  have ha : (inside H m r j K:ℝ) ≤ 2*(H/(m:ℝ)) :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (length_bound hr hh)
  have h₁ := mul_le_mul (high_decay hy) ha (Nat.cast_nonneg _)
    (by positivity)
  have h₂ := width_allow hp H j K
  have h₃ := mul_le_mul_of_nonneg_left
    (show (2:ℝ)^K ≤ cap K by exact_mod_cast cap_lower K)
    (show (0:ℝ) ≤ steps j K * (width H m j K:ℝ) by positivity)
  have h₄ := cap_allow hp hw
  unfold allowance at *
  linarith only [h₁,h₂,h₃,h₄]


def target (n H m r j K : ℕ) :=
  low n m r (cutoff j) (startAt H m j K) (endpoint n (cutoff j))
    (width H m j K) (inside H m r j K) (steps j K)

def Spike (n H j K s : ℕ) :=
  ∃ m ≤ cutoff j^(4*s), smooth (cutoff j) m ∧ ∃ r < m,
    27*allowance H m j < |(target n H m r j K).re|

theorem spike_of_major (hg : Fine K (cutoff j)) (hk : 8*n+1 ≤ (cutoff j)^K)
    (hn : (2*H)^4 ≤ n) (hj : K ≤ j) (hh : cutoff j^(4*s+498) ≤ H)
    (h : Major n H j K s) : Spike n H j K s := by
  obtain ⟨m,hm,hsm,r,hr,he⟩ := h
  refine ⟨m,hm,hsm,r,hr,?_⟩
  have h₀ := cutoff_le j
  have ht := error_allow hg hk ((Nat.div_le_self (8*n+1) (cutoff j)).trans hk)
    hsm hr (hm.trans ((Nat.pow_le_pow_right (by omega) (by omega : 4*s ≤ 4*s+498)).trans hh))
    hn (startAt H m j K) (width_large hj hm (by omega) hh)
  have hu := (Complex.abs_re_le_norm _).trans ht
  let D := diff n H m r (cutoff j) (startAt H m j K) (endpoint n (cutoff j))
  change |((D:ℂ) - target n H m r j K).re| ≤ _ at hu
  rw [Complex.sub_re,Complex.ratCast_re] at hu
  have hv := (Rat.cast_lt (K:=ℝ)).mpr he
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
    allowance_small,Rat.cast_ofNat,Rat.cast_abs] at hv
  change 64*allowance H m j/2 < |(D:ℝ)| at hv
  linarith only [hu,hv,abs_sub_abs_le_abs_sub (D:ℝ) (target n H m r j K).re]

end
end LowFreq


end A262954
