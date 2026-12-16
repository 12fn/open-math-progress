import D86
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem log_increment {x : ℝ} (hx : 0 < x) :
    x * (log (x+1) - log x) ≤ 1 ∧ 1 ≤ (x+1) * (log (x+1)-log x) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  have h' := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div (by positivity) hx.ne'] at h
  rw [Real.log_div hx.ne' (by positivity)] at h'
  have ha := mul_le_mul_of_nonneg_right h hx.le
  have hb := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ x+1)
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at ha
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at hb
  constructor <;> linarith

theorem factorial_bounds (hn : 0 < n) :
    n*log n-n+1 ≤ L n ∧ L n ≤ n*log n-n+1+log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [L]
  | succ n hn ih =>
    have he : L (n+1) = L n + log ↑(n+1:ℕ) := sum_range_succ _ _
    rw [he,Nat.cast_add_one]
    obtain ⟨hl,hu⟩ := log_increment (Nat.cast_pos (α:=ℝ) |>.mpr hn)
    constructor <;> linarith

theorem fixed_constant :
    39*log 2 ≤ 30*log 30 - 15*log 15 - 10*log 10 - 6*log 6 ∧
    30*log 30 - 15*log 15 - 10*log 10 - 6*log 6 ≤ 40*log 2 := by
  have h₁ := Real.log_le_log (by positivity) (show
    (2:ℝ)^39*(15^15*10^10*6^6) ≤ 30^30 by norm_num)
  have h₂ := Real.log_le_log (by positivity) (show
    (30:ℝ)^30 ≤ 2^40*(15^15*10^10*6^6) by norm_num)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h₁ h₂
  simp only [Real.log_pow] at h₁ h₂
  norm_num at h₁ h₂
  constructor <;> linarith

end

end A239428.Explicit
