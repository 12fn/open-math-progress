import Increments
import Block
import Large10000

namespace ArchimedesCount
open OMA.S_oeis_a244644

theorem no_carry_of_lower_violation {n d : ℕ}
    (h : a (n+d) < a n+⌊(d:ℝ)*α⌋₊) :
    a n ≠ K n ∧ Int.fract ((d:ℝ)*α) < 1/(10:ℝ)^n := by
  have he : a n ≠ K n := fun he => h.not_ge (lower_increment_of_good he d)
  have hs := (floor_or_succ n).resolve_left he
  let m := ⌊(d:ℝ)*α⌋₊
  have hk : K (n+d) = K n + m := by
    have := floor_le_count (n+d)
    have := phase_add n d
    change a (n+d) < a n + m at h
    omega
  have hd : (d:ℝ)*α-(m:ℝ) = Int.fract ((d:ℝ)*α) := by
    dsimp [m]
    simpa only [← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) alpha_pos.le),Int.cast_natCast]
      using Int.self_sub_floor ((d:ℝ)*α)
  have hh : (↑(n+d):ℝ)*α+c₀ < (K (n+d):ℝ)+1 := Nat.lt_floor_add_one _
  rw [hk] at hh
  push_cast at hh
  refine ⟨he,?_⟩
  linarith only [hh,hd,(exceptional_phase he).2]

theorem positive_rotation_lower {d : ℕ} (hd : 0 < d) :
    1/(2*(5:ℝ)^d) < Int.fract ((d:ℝ)*α) := by
  let m := ⌊(d:ℝ)*α⌋₊
  have hm : d ≤ m := by
    apply (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) alpha_pos.le)).mpr
    simpa using mul_le_mul_of_nonneg_left one_le_alpha (Nat.cast_nonneg (α:=ℝ) d)
  have hpi : (4:ℕ)^m < 10^d := by
    have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) alpha_pos.le)
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) h
    change (4:ℝ)^(m:ℝ) ≤ 4^((d:ℝ)*α) at hpow
    rw [Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num),
      show Real.log 4*((d:ℝ)*α) = d*Real.log 10 by unfold α; field_simp,
      Real.exp_nat_mul,Real.exp_log (by norm_num)] at hpow
    refine lt_of_le_of_ne (by exact_mod_cast hpow) ?_
    intro he
    have hf : 5 ∣ (10:ℕ)^d := dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self _ hd.ne')
    rw [←he] at hf
    exact (by decide : ¬5 ∣ 4) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hf)
  have hg : (4:ℝ)^m + (2:ℝ)^d ≤ 10^d := by
    have he : (4:ℕ)^m = 2^d * 2^(2*m-d) := by
      rw [←pow_add,show d+(2*m-d) = 2*m by omega,pow_mul]; norm_num
    have h10 : (10:ℕ)^d = 2^d*5^d := by rw [←mul_pow]; norm_num
    rw [he,h10] at hpi
    have hdiff := (Nat.mul_lt_mul_left (by positivity : 0 < (2:ℕ)^d)).mp hpi
    have hn : (4:ℕ)^m+2^d ≤ 10^d := by
      rw [he,h10,←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hdiff
    exact_mod_cast hn
  have h10 : (10:ℝ)^d = 2^d*5^d := by rw [←mul_pow]; norm_num
  let x := (4:ℝ)^m/(10:ℝ)^d
  have hx : 0 < x := by dsimp [x]; positivity
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h4eq : Real.log 4 = 2*Real.log 2 := by convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
  have h4' : Real.log 4 < 2 := by linarith [h4eq,Real.log_two_lt_d9]
  have hry := Real.log_le_sub_one_of_pos hx
  have hid : -Real.log x = ((d:ℝ)*α-m)*Real.log 4 := by
    unfold x α
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    field_simp
    <;> ring
  have hfrac : (d:ℝ)*α-(m:ℝ) = Int.fract ((d:ℝ)*α) := by
    dsimp [m]
    simpa only [← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) alpha_pos.le),Int.cast_natCast]
      using Int.self_sub_floor ((d:ℝ)*α)
  rw [hfrac] at hid
  have hx' : x * 10^d = (4:ℝ)^m := by dsimp [x]; field_simp
  have hph := mul_le_mul_of_nonneg_right hry (show 0 ≤ (10:ℝ)^d by positivity)
  have hone : 1 ≤ (Int.fract ((d:ℝ)*α)*Real.log 4)*5^d := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^d)).mp
    rw [h10] at hx' hph hg
    nlinarith only [hg,hx',hph,
      congrArg (fun y : ℝ => y*(2:ℝ)^d*5^d) hid]
  apply (div_lt_iff₀ (by positivity)).mpr
  have hfpos : 0 < Int.fract ((d:ℝ)*α) := by
    rcases (Int.fract_nonneg ((d:ℝ)*α)).eq_or_lt with he | he
    · rw [←he] at hone; norm_num at hone
    · exact he
  have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h4' hfpos)
    (by positivity : (0:ℝ)<5^d)
  linarith

theorem local_lower_increment (n d : ℕ) (hd : d ≤ n) :
    a n+⌊(d:ℝ)*α⌋₊ ≤ a (n+d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd'
  · simp
  by_contra! hv
  have hh := (positive_rotation_lower hd').trans (no_carry_of_lower_violation hv).2
  have hn : 2*(5:ℝ)^d ≤ 10^n := by
    have h2 : (2:ℝ)^1 ≤ 2^d := pow_le_pow_right₀ (by norm_num) hd'
    calc
      _ ≤ (2:ℝ)^d*5^d := by gcongr; simpa using h2
      _ = (10:ℝ)^d := by rw [←mul_pow]; norm_num
      _ ≤ 10^n := pow_le_pow_right₀ (by norm_num) hd
  exact hh.not_ge (one_div_le_one_div_of_le (by positivity) hn)

theorem balanced_short_blocks (n d : ℕ) (hd : d ≤ 10^10000) :
    a n+⌊(d:ℝ)*α⌋₊ ≤ a (n+d) ∧ a (n+d) ≤ a n+⌈(d:ℝ)*α⌉₊ := by
  refine ⟨?_,upper_increment n d⟩
  rcases le_or_gt d n with h | h
  · exact local_lower_increment n d h
  · exact lower_increment_of_good (floor_through_ten_pow_10000 n (h.le.trans hd)) d

end ArchimedesCount
