import J33
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

open Real (exp)

def repeats (d : ℕ) := 8192*(22+Nat.log 2 d)
def tours (d : ℕ) := 32*(d+2)

theorem power_half {x : ℝ} (hx : 0 ≤ x) (hn : (n:ℝ)*(x-1) = -1) :
    x^n ≤ 1/2 := by
  have hh : x ≤ exp (x-1) := by linarith only [Real.add_one_le_exp (x-1)]
  apply (pow_le_pow_left₀ hx hh n).trans
  rw [← Real.exp_nat_mul,hn,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])

theorem repeat_bound (d : ℕ) :
    rho^repeats d ≤ 1/((2:ℝ)^(22+Nat.log 2 d)) := by
  have he : rho^8192 ≤ 1/2 := power_half (by unfold rho;positivity) (by unfold rho;norm_num1)
  rw [repeats,pow_mul,← one_pow (22+Nat.log 2 d) (M:=ℝ),← div_pow]
  exact pow_le_pow_left₀ (by unfold rho;positivity) he _

theorem tour_bound (d : ℕ) :
    (31/32:ℝ)^tours d * 2^d ≤ 1/4 := by
  have he : (31/32:ℝ)^32 ≤ 1/2 := power_half (by norm_num) (by norm_num)
  rw [tours,pow_mul]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (by positivity)).trans
  rw [div_pow,one_pow,pow_add]
  field_simp
  norm_num

theorem exponent (d : ℕ) :
    32*(d:ℝ)*(16641*rho^repeats d) ≤ 1/3 := by
  have h : (d:ℝ) < 2^(Nat.log 2 d+1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) d
  have he := repeat_bound d
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 16641)) (by positivity : 0 ≤ 32*(d:ℝ))).trans
  rw [pow_add]
  rw [pow_succ] at h
  field_simp
  linarith only [h,Nat.cast_nonneg (α:=ℝ) d]

end
end A239428.Cyclic
