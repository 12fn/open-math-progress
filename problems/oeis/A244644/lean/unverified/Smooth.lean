import Unique

namespace ArchimedesCount
open OMA.S_oeis_a244644

theorem one_le_alpha : 1 ≤ α := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num))).2
  simpa using Real.log_le_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ) ≤ 10)

theorem le_index (n : ℕ) : n ≤ K n := by
  apply (Nat.le_floor_iff (phase_nonneg n)).mpr
  nlinarith [mul_le_mul_of_nonneg_left one_le_alpha (Nat.cast_nonneg (α:=ℝ) n),intercept_pos]

theorem index_add_lower (n d : ℕ) : K n+d ≤ K (n+d) := by
  apply (Nat.le_floor_iff (phase_nonneg (n+d))).mpr
  push_cast
  have h : (K n:ℝ) ≤ (n:ℝ)*α+c₀ := Nat.floor_le (phase_nonneg n)
  nlinarith [mul_le_mul_of_nonneg_left one_le_alpha (Nat.cast_nonneg (α:=ℝ) d)]

noncomputable def mExp (n : ℕ) := 2*K n - n
theorem mExp_add (n : ℕ) : mExp n+n = 2*K n := by
  unfold mExp; have := le_index n; omega
theorem mExp_mono : Monotone mExp := by
  intro n m h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have := index_add_lower n d
  unfold mExp; omega

theorem power_factor (n : ℕ) : (4:ℝ)^(K n) = 2^(mExp n)*(2:ℝ)^n := by
  rw [← pow_add, mExp_add, pow_mul]; norm_num

theorem smooth_window {n : ℕ} (he : a n ≠ K n) :
    0 < (2:ℝ)^(mExp n)-A*5^n ∧ (2:ℝ)^(mExp n)-A*5^n < 1/(9*2^n) := by
  have h := exceptional_window he
  have hu := h.2.trans (margin_lt (K n))
  have hf : (4:ℝ)^(K n)-A*10^n = ((2:ℝ)^(mExp n)-A*5^n)*2^n := by
    rw [power_factor,show (10:ℝ) = 5*2 by norm_num,mul_pow]; ring
  rw [hf] at hu
  have hlo := hf ▸ h.1
  have ht : 0 < (2:ℝ)^n := by positivity
  constructor
  · exact (mul_pos_iff_of_pos_right ht).mp hlo
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [hu]

theorem transition_necessary (h : type_of% @OMA.S_oeis_a244644.main)
    (n k : ℕ) (hk : A*10^n < (4:ℝ)^k) : b < (4:ℝ)^k - A*10^n := by
  have hg := main_iff_all_good.mp h n
  have hle : K n ≤ k := by
    by_contra! hh
    have hpow := pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) (show k+1 ≤ K n by omega)
    rw [pow_succ] at hpow
    linarith [(bracket n).1]
  linarith [gap_of_good hg, pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) hle]

end ArchimedesCount
