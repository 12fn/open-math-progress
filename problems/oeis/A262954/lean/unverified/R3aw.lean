import R3av
open OMA.S_oeis_a262954
namespace A262954

namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}
variable {s i : ℕ}

variable {K : ℕ}

theorem near_lower (hn : (2*H)^4 ≤ n) (hx : 0 < X)
    (hh : X*(cutoff j)^(256+s) ≤ H) (hs : 243 ≤ s) (hl : 1 ≤ Real.log (cutoff j))
    (hu : 1 ≤ U) (ht : Real.log X ≤ U * Real.log (cutoff j))
    (hk : 2*U ≤ k+2) (he : 4*budget U*(4*U)^k ≤ Real.log (cutoff j))
    (hK : 8*n+1 ≤ (cutoff j)^K) :
    scale n H (cutoff j) * ((1/(4*U))^k - 2^243/2^s * Real.exp (4*(U+7)) -
      8*((K:ℝ)+1)*2^K/cutoff j) ≤
      ∑ i ∈ pool n H (cutoff j), near X (Sift.residual n i) := by
  have h₁ := partial_lower hn hx hh hl hu ht hk he
  have h₂ := (abs_le.mp (near_error hn hK hh hs)).1
  rw [mul_sub]
  linarith only [h₁,h₂]

theorem far_upper (hn : (4*H)^4 ≤ n) (hf : ¬GoalAt n) (hx : 0 < X)
    (hh : X*(cutoff j)^(256+s) ≤ H) (hs : 243 ≤ s) (hl : 1 ≤ Real.log (cutoff j))
    (hu : 1 ≤ U) (ht : Real.log X ≤ U * Real.log (cutoff j))
    (hk : 2*U ≤ k+2) (he : 4*budget U*(4*U)^k ≤ Real.log (cutoff j))
    (hK : 8*n+1 ≤ (cutoff j)^K) :
    ∑ i ∈ pool n H (cutoff j), far X (Sift.residual n i) ≤
      4 - scale n H (cutoff j) * ((1/(4*U))^k - 2^243/2^s * Real.exp (4*(U+7)) -
      8*((K:ℝ)+1)*2^K/cutoff j) := by
  have hz := lt_trans Nat.zero_lt_one (cutoff_le j)
  have hh' : X ≤ H := (Nat.le_mul_of_pos_right _ (by positivity)).trans hh
  have hn' : (2*H)^4 ≤ n := le_trans (Nat.pow_le_pow_left (by omega) 4) hn
  have hd := near_lower hn' hx hh hs hl hu ht hk he hK
  linarith only [hd,pool_far hn hh' hf (cutoff j)]


set_option exponentiation.threshold 4096

def Ready (j K : ℕ) :=
  1 ≤ Real.log (cutoff j) ∧ 4*budget 10*40^20 ≤ Real.log (cutoff j) ∧
    (2:ℝ)^130 * ((K:ℝ)+1)*2^K ≤ cutoff j

theorem margin (hr : Ready j K) :
    1/(2:ℝ)^120 ≤ (1/(4*10:ℝ))^20 - 2^243/2^744 * Real.exp (4*(10+7)) -
      8*((K:ℝ)+1)*2^K/cutoff j := by
  have he : Real.exp (4*(10+7)) ≤ (3:ℝ)^68 := by
    have hu := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 68
    rw [← Real.exp_nat_mul] at hu
    norm_num at hu ⊢
    exact hu
  have hz := lt_trans Nat.zero_lt_one (cutoff_le j)
  have hk : 8*((K:ℝ)+1)*2^K/cutoff j ≤ 1/(2:ℝ)^124 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hl : 0 ≤ ((K:ℝ)+1)*2^K := by positivity
    linarith only [hl,hr.2.2]
  apply le_trans _ (sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^243/2^744)) _) hk)
  norm_num

theorem interval_far (hn : (4*H)^4 ≤ n) (hf : ¬GoalAt n)
    (hh : (cutoff j)^1010 ≤ H) (hr : Ready j K) (hk : 8*n+1 ≤ (cutoff j)^K)
    (hx : 0 < X) (hx' : X ≤ (cutoff j)^10) :
    ∑ i ∈ pool n H (cutoff j), far X (Sift.residual n i) ≤
      4 - scale n H (cutoff j) * (1/2^120) := by
  have hl : X*(cutoff j)^(256+744) ≤ H :=
    (Nat.mul_le_mul_right _ hx').trans (by rw [← pow_add]; exact hh)
  have ht : Real.log X ≤ 10 * Real.log (cutoff j) := by
    have he := Real.log_le_log (by exact_mod_cast hx : (0:ℝ) < X) (by exact_mod_cast hx' :
      (X:ℝ) ≤ ↑((cutoff j)^10))
    rw [Nat.cast_pow,Real.log_pow] at he
    exact_mod_cast he
  exact (far_upper (k:=20) hn hf hx hl (by decide) hr.1 (by norm_num) ht
    (by norm_num) (by rw [show (4:ℝ)*10=40 by norm_num]; exact hr.2.1) hk).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (margin hr) (scale_nn ..)) _)

end
end Straight

end A262954
