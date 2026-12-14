import Smooth

namespace ArchimedesCount
open OMA.S_oeis_a244644

theorem exception_spacing {n d : ℕ} (hd : 0 < d) (he : a n ≠ K n) (he' : a (n+d) ≠ K (n+d)) :
    9*(4:ℝ)^(K n) < 5^d := by
  let j := mExp (n+d)-mExp n
  let e (v : ℕ) := (2:ℝ)^(mExp v)-A*5^v
  have hj : mExp n+j = mExp (n+d) := Nat.add_sub_of_le (mExp_mono (by omega))
  have hid : (5:ℝ)^d * e n - e (n+d) = (2:ℝ)^(mExp n)*(5^d-2^j) := by
    dsimp [e]
    rw [← hj,pow_add,pow_add]
    ring
  have hne : (5:ℕ)^d ≠ 2^j := by
    intro h
    have hh : 5 ∣ (5:ℕ)^d := dvd_pow_self _ hd.ne'
    rw [h] at hh
    exact (by decide : ¬5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hh)
  have h₀ := smooth_window he
  have h₁ := smooth_window he'
  change 0 < e n ∧ e n < _ at h₀
  change 0 < e (n+d) ∧ e (n+d) < _ at h₁
  have hpos : 0 < (2:ℝ)^n := by positivity
  have hg : (2:ℝ)^(mExp n) ≤ 5^d*e n-e (n+d) := by
    rw [hid]
    rcases lt_or_gt_of_ne hne with h | h
    · have hh : (5:ℝ)^d+1 ≤ 2^j := by exact_mod_cast h
      have hz : 1 ≤ (2:ℝ)^(mExp n) := one_le_pow₀ (by norm_num)
      have hz' : 1 ≤ (2:ℝ)^(n+d) := one_le_pow₀ (by norm_num)
      have hu : e (n+d) < 1 := h₁.2.trans_le ((div_le_one (by positivity)).2 (by linarith))
      have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^(mExp n))
      have hp := mul_pos (by positivity : 0 < (5:ℝ)^d) h₀.1
      exfalso
      nlinarith only [hh',hid,hu,hz,hp]
    · have hh : (2:ℝ)^j+1 ≤ 5^d := by exact_mod_cast h
      exact le_mul_of_one_le_right (by positivity) (by linarith)
  have h2 := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mp h₀.2) (by positivity : 0 < (5:ℝ)^d)
  have h3 := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 9*(2:ℝ)^n)
  rw [power_factor]
  nlinarith only [h2,h3,mul_pos h₁.1 hpos]

theorem double_lt_next_exception {n d : ℕ} (hd : 0 < d)
    (he : a n ≠ K n) (he' : a (n+d) ≠ K (n+d)) : 2*n < n+d := by
  have h := exception_spacing hd he he'
  have hA : 1/4 < A := by
    have hh : (3:ℝ)^3 < Real.pi^3 := by gcongr; exact Real.pi_gt_three
    unfold A; linarith
  by_contra! hn
  have hd' : (5:ℝ)^d ≤ (5:ℝ)^n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hN : (5:ℝ)^n ≤ 10^n := by gcongr <;> norm_num
  have hmul := mul_lt_mul_of_pos_right hA (by positivity : 0 < (10:ℝ)^n)
  linarith [(bracket n).2, show (0:ℝ) < 10^n by positivity]

end ArchimedesCount
