import WtZero

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

open Wide (height)
open Window (norms budget)
open OMA.S_oeis_a262954 (a)

theorem score_le (hx : x^4<n) (hl : 8*n+1≤X) :
    |score n X (res n x)| ≤ |norms n x 1 0| * (log X+eulerMascheroniConstant) := by
  have he : res n x+8*x^4=8*n+1 := by unfold res;omega
  have hr : res n x%8=1 := by unfold res;omega
  have hp : 1≤res n x := by omega
  have hh : 0≤ log (res n x:ℝ) := log_nonneg (by exact_mod_cast hp)
  have ht : log (res n x:ℝ)≤ log X := log_le_log (by positivity)
    (by exact_mod_cast (show res n x≤X by omega))
  have hg := Uniform.gamma_range.1
  by_cases hc : clear n (res n x)
  · rw [hc.score_eq hr,norms,one_mul,zero_mul,add_zero,abs_mul,
      abs_of_nonneg (by linarith : 0≤ log X+eulerMascheroniConstant-log (res n x:ℝ)/2)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (abs_nonneg _)
  unfold clear at hc
  push Not at hc
  obtain ⟨p,hp',hd,ha⟩ := hc
  rw [score_zero hp' ha (common_square hp' ha hd he) hp,abs_zero]
  exact mul_nonneg (abs_nonneg _) (by linarith)

theorem score_total (hn : 40000000<n) (hl : 8*n+1≤X) :
    ∑ x∈range (height n), |score n X (res n x)| ≤
    budget n * (log X+eulerMascheroniConstant) := by
  apply (sum_le_sum (fun x hx => score_le ((Wide.setup hn).lt (mem_range.mp hx)) hl)).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (Window.oriented.all_norms (by norm_num [Window.oriented] : Window.oriented 1 0) hn)
    (add_nonneg (log_nonneg (by exact_mod_cast (by omega : 1≤X))) Uniform.gamma_range.1)

def actual (n X : ℕ) := ∑ x∈range (height n), score n X (res n x)
def shortfall (n X : ℕ) := height n * forecast (rated n) X - actual n X

theorem shortfall_le (hn : 40000000<n) (hl : 8*n+1≤X) :
    height n / (6:ℝ) - budget n * (log X+eulerMascheroniConstant) ≤ shortfall n X := by
  unfold shortfall
  apply sub_le_sub
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (uniform_forecast n (by omega)) (Nat.cast_nonneg _)
  exact ((le_abs_self _).trans (abs_sum_le_sum_abs ..)).trans (score_total hn hl)

end
end A262954.LogMean

