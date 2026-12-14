import RationalEstimate6
namespace FourSquareRefinement.RationalSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

open Real
noncomputable def amp (L : ℕ) := 10^6*log L

lemma amp_cost (h : 10^24≤log L) :
    0≤amp L ∧ amp L≤L ∧ (10000+32^64)*amp L^64≤(L:ℝ) := by
  have ht : 1≤amp L := by unfold amp;linarith
  have hp : 0<amp L := by linarith
  have hc : (64*amp L)^64≤(L:ℝ) := by
    have hl : 0<(L:ℝ) := by
      by_contra! he
      have : (L:ℝ)=0 := le_antisymm he (by positivity)
      rw [this,log_zero] at h;linarith
    apply (log_le_log_iff (by positivity) hl).mp
    have hlog : 0<log L := by linarith
    have he := log_le_sub_one_of_pos (show 0<log L/128 by positivity)
    rw [log_div hlog.ne' (by norm_num)] at he
    have hh : log (64000000:ℝ)≤26*log 2 := by
      have hv := log_le_log (by norm_num : (0:ℝ)<64*10^6) (show (64:ℝ)*10^6≤2^26 by norm_num)
      rw [log_pow] at hv
      norm_num at hv;exact hv
    rw [log_pow,amp,← mul_assoc,log_mul (by norm_num) hlog.ne']
    norm_num
    linarith only [hh,he,h,log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<128)]
  have hu : (10000+32^64)*amp L^64≤(L:ℝ) := by
    rw [mul_pow] at hc
    exact (mul_le_mul_of_nonneg_right (by norm_num : (10000:ℝ)+32^64≤64^64) (by positivity)).trans hc
  have hm := pow_le_pow_right₀ ht (show 1≤64 by decide)
  rw [pow_one] at hm
  exact ⟨hp.le,by linarith only [hu,hm,hp],hu⟩

end FourSquareRefinement.RationalSum
