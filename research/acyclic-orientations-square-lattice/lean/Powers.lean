import Mathlib
namespace Grid

theorem power_test : 930550 * 100000 ^ 13 < (287829 : ℕ) ^ 13 := by decide +kernel

theorem stronger_cap : (930550:ℝ) ^ (1/13:ℝ) < 287829/100000 := by
  have u : (930550:ℝ) < (287829/100000:ℝ)^(13:ℕ) := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast power_test
  have v := Real.rpow_lt_rpow (by norm_num) u (show (0:ℝ) < 1/13 by norm_num)
  rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ 287829/100000),
    show (↑(13:ℕ):ℝ)*(1/13) = 1 by norm_num, Real.rpow_one] at v
  exact v

#print axioms Grid.stronger_cap
end Grid
