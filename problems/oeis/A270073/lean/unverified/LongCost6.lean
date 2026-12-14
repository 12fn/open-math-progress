import LongPool6
namespace FourSquareRefinement.LongSum
open Finset Real Weight Transfer RationalSum
variable {p L d r N : ℕ}


noncomputable def scale (L : ℕ) := 10^15*log L

lemma cost (hr : 0<r) (hh : 2*r≤10^9) (hp : 0<L) (h : 10^24≤log L) :
    0≤ scale L ∧ 8*scale L≤L ∧
    (10^25+(r:ℝ)^(2*r))*scale L^(2*r)≤(L:ℝ) := by
  have ht : 1≤ scale L := by unfold scale;linarith
  have hv : 0< scale L := by linarith
  have hu : (2:ℝ)*r≤10^9 := by exact_mod_cast hh
  have hl : 0<(L:ℝ) := by positivity
  have hc : ((10:ℝ)^26*scale L)^(2*r)≤L := by
    apply (log_le_log_iff (by positivity) hl).mp
    have ho : 0<log L := by linarith
    have he := log_le_sub_one_of_pos (show 0<log L/10^12 by positivity)
    rw [Real.log_div ho.ne' (by positivity),log_pow] at he
    rw [log_pow,log_mul (by positivity) (by positivity),log_pow,scale,log_mul (by positivity)
      ho.ne',log_pow]
    push_cast at he ⊢
    have ha := log_le_sub_one_of_pos (show 0<(10:ℝ) by norm_num)
    apply le_trans (b:=((2:ℝ)*r)*(log L/10^9))
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    nth_rw 2 [show log L=10^9*(log L/10^9) by ring]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  have hz : 1≤(10:ℝ)^26*scale L := by linarith
  have hn : 1≤2*r := by omega
  refine ⟨hv.le,?_,?_⟩
  · have hq := (pow_le_pow_right₀ hz hn).trans hc
    rw [pow_one] at hq
    linarith
  rw [mul_pow] at hc
  apply le_trans _ hc
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₁ : (10:ℝ)^25≤(10^25)^(2*r) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10^25) hn
  have h₂ : (r:ℝ)^(2*r)≤(10^25)^(2*r) := by
    apply pow_le_pow_left₀ (by positivity);linarith
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) hn)
    (show 0≤((10:ℝ)^25)^(2*r) by positivity)
  rw [← mul_pow,pow_one] at h₃
  rw [show (10:ℝ)^26=10*10^25 by ring]
  linarith

end FourSquareRefinement.LongSum
