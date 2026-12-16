import PD
namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

theorem big_log {x : ℝ} (hx : 32000000 ≤ x) : 2 * √x * log x ≤ x/100 := by
  have hp : 0 < x := by linarith
  have hl : 5000 ≤ √x := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hg : log x ≤ 2*(√x / 10000 + 10) := by
    have h := log_linear (show 0 < √x by positivity)
    rw [Real.log_sqrt hp.le] at h
    linarith
  apply (mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*√x by positivity)).trans
  nlinarith [Real.sq_sqrt hp.le]

theorem theta_lower (h : 32000000 ≤ n) :
    91/100*n-500 ≤ θ n := by
  have h' : (32000000:ℝ) ≤ n := by exact_mod_cast h
  linarith [psi_lower (show 30 ≤ n by omega),
    Chebyshev.psi_sub_theta_le (by linarith : (1:ℝ) ≤ n),big_log h']

theorem log_million {x : ℝ} (hx : 0 < x) : log x ≤ x / 1000000 + 14 := by
  have hb := log_le_log (by norm_num) (by norm_num : (1000000:ℝ) ≤ 2^20)
  rw [log_pow] at hb
  push_cast at hb
  have ht := log_le_sub_one_of_pos (show 0 < x / 1000000 by positivity)
  rw [log_div hx.ne' (by norm_num)] at ht
  linarith [Real.log_two_lt_d9]

theorem theta_upper (n : ℕ) : θ n ≤ 1111/1000*n + 15001 := by
  have hu := theta_le_psi (n:ℝ)
  linarith [psi_upper n,log_million (show 0 < (n:ℝ)+1 by positivity)]

theorem theta_gap (hq : 800000 ≤ Q) :
    3*(Q:ℝ) ≤ θ (↑(41*Q+Q/2) : ℝ) - θ (↑(31*Q) : ℝ) := by
  have hb := theta_lower (n:=41*Q+Q/2) (by omega)
  have ha := theta_upper (31*Q)
  have h : (800000:ℝ) ≤ Q := by exact_mod_cast hq
  have hf : (Q:ℝ) ≤ 2 * ↑(Q/2)+1 := by exact_mod_cast (show Q ≤ 2*(Q/2)+1 by omega)
  push_cast at ha hb ⊢
  linarith


end
end OMA.A274721.Gap.Primes
