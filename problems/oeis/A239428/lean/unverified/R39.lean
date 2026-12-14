import R38
namespace A239428.Translates
open A239428.Sift A239428.Frequency
open Triple (order base)
open Finset Filter
open Real (log)

theorem compression {N E F M k K u : ℕ} (hn : 0 < N) (hk : 160*rank k^2 ≤ k)
    (he : N ≤ 8*k^2*E) (hc : E^(rank k+1) ≤ 4*(8*F)^rank k*M)
    (hu : 1+10*log K ≤ 41*u) (hm : M * (base 8 * log (scale k))^rank k ≤
      32*N*(8*(1+10*log K))^rank k) :
    N * base 8 ≤ (4096*1280*8*328:ℝ)*k*(rank k:ℝ)*u*F := by
  let s := rank k
  have hs : 0 < s := rank_pos k
  have he' : (N:ℝ) ≤ 8*(k:ℝ)^2*E := by exact_mod_cast he
  have hc' : (E:ℝ)^(s+1) ≤ 4*(8*(F:ℝ))^s*M := by exact_mod_cast hc
  have hp : 0 < E := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at he;omega
  have hb := Triple.base_pos 8
  have hl := Real.log_natCast_nonneg (scale k)
  obtain ⟨h₁,_⟩ := scale_logs hk
  have h₃ : N*base 8 ≤ 1280*k*s*(E:ℝ)*(base 8 * log (scale k)) := by
    change (k:ℝ) ≤ 160*s*log (scale k) at h₁
    linarith only [mul_le_mul_of_nonneg_right he' hb.le,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (k:ℝ)*E*base 8 by positivity)]
  have hv : (M:ℝ)*(base 8 * log (scale k))^s ≤ 32*N*(328*(u:ℝ))^s := by
    refine hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by positivity))
    · have := Real.log_natCast_nonneg K
      positivity
    · linarith only [hu]
  have hx : (128:ℝ)*N ≤ 4096^s*E := by
    have hh : (k:ℝ)^2 ≤ 4^s := by
      have ht : (k:ℝ) ≤ 2^s := by exact_mod_cast pow_rank k
      have hu := pow_le_pow_left₀ (by positivity) ht 2
      rwa [← pow_mul,mul_comm s, pow_mul,show (2:ℝ)^2=4 by norm_num] at hu
    have ha : (1024:ℝ) ≤ 1024^s := le_self_pow₀ (by norm_num) hs.ne'
    have ht := mul_le_mul ha hh (sq_nonneg _) (by positivity)
    rw [← mul_pow,show (1024:ℝ)*4=4096 by norm_num] at ht
    linarith only [he',mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) E)]
  apply le_of_pow_le_pow_left₀ hs.ne' (by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < E by positivity)
  change (N * base 8)^s * E ≤ ((4096*1280*8*328:ℝ)*k*(s:ℝ)*u*F)^s * E
  calc
    _ ≤ (1280*k*s*(E:ℝ)*(base 8 * log (scale k)))^s * E :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity)
    _ = (1280*k*(s:ℝ))^s * (E:ℝ)^(s+1) * (base 8 * log (scale k))^s := by
      rw [pow_succ,mul_pow (_ * (E:ℝ)),mul_pow (1280*k*(s:ℝ))]
      ring
    _ ≤ (1280*k*(s:ℝ))^s * (4*(8*(F:ℝ))^s*M) * (base 8 * log (scale k))^s := by gcongr
    _ = ((1280*k*(s:ℝ))^s*4*(8*(F:ℝ))^s) * (M * (base 8 * log (scale k))^s) := by ring
    _ ≤ ((1280*k*(s:ℝ))^s*4*(8*(F:ℝ))^s) * (32*N*(328*(u:ℝ))^s) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = 128*N*((1280*k*(s:ℝ))*(8*F)*(328*u))^s := by simp only [mul_pow];ring
    _ ≤ (4096^s*E)*((1280*k*(s:ℝ))*(8*F)*(328*u))^s :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by
      rw [mul_right_comm,← mul_pow]
      congr 2
      ring

theorem frequency :
    ∀ᶠ N : ℕ in atTop, N * base 8 ≤
      (4096*1280*8*328:ℝ)*order N*(rank (order N):ℝ)^2*(targets N).card := by
  filter_upwards [enough,Triple.order_tends.eventually rank_small,
    eventually_gt_atTop 0] with N he hk hn
  obtain ⟨M,h₁,h₂⟩ := prepare hn hk he
  rw [sq,← mul_assoc _ _ (↑(rank (order N)):ℝ)]
  exact compression hn hk he h₁ (scale_logs hk).2 h₂
end A239428.Translates
#print axioms A239428.Translates.frequency
