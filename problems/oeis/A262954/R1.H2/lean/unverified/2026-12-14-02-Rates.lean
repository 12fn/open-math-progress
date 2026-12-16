import TrueTail
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

def invU (w : ℕ) := 2^1024*w^2
def costU (w : ℕ) := 2^60*w^14*(2^w)^8
def spend (w : ℕ) := 16*costU w*invU w
def horiz (b : ℕ) := 2^(b/4-2)
def startQ (b w : ℕ) := horiz b / spend w
def endQ (b : ℕ) := 2^endB b

theorem invU_pos (hw : 64≤w) : 0 < invU w := by
  have : 0<w := by omega
  unfold invU;positivity
theorem costU_pos (hw : 64≤w) : 0<costU w := by
  have : 0<w := by omega
  unfold costU;positivity
theorem spend_pos (hw : 64≤w) : 0<spend w :=
  Nat.mul_pos (Nat.mul_pos (by decide) (costU_pos hw)) (invU_pos hw)

theorem invU_le (hw : 64≤w) : 1/(invU w:ℝ) ≤ scaleUp w := by
  have h₀ : 0<w := by omega
  have hv : (1:ℝ)<zone w := by
    exact_mod_cast (Nat.le_self_pow (by omega : 65536*w≠0) 2 : 1<zone w)
  have hl : Real.log (zone w) ≤ 2^16*w := by
    rw [zone,Nat.cast_pow,Real.log_pow]
    push_cast
    have h := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show (0:ℝ)≤65536*w by positivity)
    linarith
  have hh := Real.log_le_log (Real.log_pos hv) hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
  have hz := invU_pos hw
  rw [scaleUp,seed,le_div_iff₀ (by norm_num),← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by norm_num),Real.log_div (by norm_num) (by positivity),
    Real.log_one,invU,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    show (8:ℝ)=2^3 by norm_num,Real.log_pow]
  push_cast at hh ⊢
  linarith only [hh,Real.log_two_gt_d9,Real.log_two_lt_d9,
    Real.log_nonneg (show (1:ℝ)≤w by exact_mod_cast h₀)]

theorem costU_le (g : LargeAt n w) (hw : rankBits n = w) : cost n ≤ costU w := by
  have ht := g.wide
  have hv : 4*Nat.log 2 (bits n)+54 ≤ 5*w := by unfold rankBits at hw;omega
  have hs : bits n+2 ≤ 2*2^w := by have := g.high;have := g.linear;omega
  have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hv 14) (Nat.pow_le_pow_left hs 8)
  rw [cost,costU]
  suffices h : (4*Nat.log 2 (bits n)+54)^14*(bits n+2)^8 ≤ 2^60*w^14*(2^w)^8 by
    exact_mod_cast h
  rw [mul_pow 5,mul_pow 2  _ 8] at hh
  exact hh.trans (by
    rw [← mul_assoc,mul_right_comm (5^14)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end
end A262954.Window
