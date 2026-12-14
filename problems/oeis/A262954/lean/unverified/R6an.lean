import R6am
open OMA.S_oeis_a262954
namespace A262954
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}

open ArithmeticFunction

def rate (p : ℕ) : ℝ := (if p%8=3 then 2 else if p%8=5 then 4 else 0)/p
def lambda (p : ℕ) : ℝ := 1.5*(Λ p/p)+0.5*(sign4 p*Λ p/p) -
  0.5*(Eight.symb true p*Λ p/p) - 1.5*(Eight.symb false p*Λ p/p)
def weight (p : ℕ) : ℝ :=
  1.5+0.5*sign4 p-0.5*Eight.symb true p-1.5*Eight.symb false p

theorem rate_nn (p : ℕ) : 0 ≤ rate p := by unfold rate;split_ifs <;> positivity

theorem weight_lower (p : ℕ) :
    (if p%8=3 then 2 else if p%8=5 then (4:ℝ) else 0) ≤ weight p := by
  have h₁ : p%4=p%8%4 := by omega
  have h₂ := Nat.mod_lt p (by decide : 0 < 8)
  unfold weight Eight.symb sign4
  rw [h₁]
  interval_cases (p%8) <;> norm_num

theorem lambda_eq (p : ℕ) : lambda p = weight p * Λ p/p := by unfold lambda weight;ring

theorem lambda_nn (p : ℕ) : 0 ≤ lambda p := by
  rw [lambda_eq]
  have hh : 0 ≤ weight p := le_trans (by split_ifs <;> norm_num) (weight_lower p)
  exact div_nonneg (mul_nonneg hh vonMangoldt_nonneg) (by positivity)

theorem rate_log (hp : p.Prime) : rate p * Real.log p ≤ lambda p := by
  rw [lambda_eq,vonMangoldt_apply_prime hp,rate,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (weight_lower p)
    (Real.log_nonneg (by exact_mod_cast hp.pos))) (by positivity)

theorem lambda_sum (hn : 0 < n) :
    |(∑ p ∈ Icc 1 n, lambda p) - 1.5 * Real.log n| ≤ 240 := by
  unfold lambda
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum]
  have h₁ := abs_le.mp (Eight.twisted_le true hn)
  have h₂ := abs_le.mp (Eight.twisted_le false hn)
  have h₃ := abs_le.mp (twisted_le hn)
  unfold Eight.twisted at h₁ h₂
  unfold twisted at h₃
  rw [abs_le]
  constructor <;> linarith only [mertens_le hn,mertens_lower hn,h₁,h₂,h₃]

def edge (u : ℝ) := ⌊Real.exp u⌋₊

theorem edge_spec (hu : 0 ≤ u) :
    0 < edge u ∧ u-1 ≤ Real.log (edge u) ∧ Real.log (edge u) ≤ u := by
  have hp : 0 < edge u := (Nat.le_floor_iff (Real.exp_pos u).le).mpr (by
    simpa using Real.one_le_exp hu)
  have hl : (1:ℝ) ≤ edge u := by exact_mod_cast hp
  have hh : 0 < (edge u:ℝ) := by positivity
  refine ⟨hp,?_, (Real.log_le_iff_le_exp hh).mpr (Nat.floor_le (Real.exp_pos u).le)⟩
  have ht : Real.exp u < (edge u:ℝ)+1 := Nat.lt_floor_add_one _
  have he := Real.log_le_log (Real.exp_pos u) (show Real.exp u ≤ 2*edge u by linarith)
  rw [Real.log_exp,Real.log_mul (by norm_num) hh.ne'] at he
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

end
end Tight

end A262954
