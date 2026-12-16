import SizePlan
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

def zone (w : ℕ) := 2^(65536*w)
def scaleUp (w : ℕ) := seed (zone w)/8
def slack (w : ℕ) : ℝ := 1/2^(400*w)

theorem LargeAt.zone (g : LargeAt n w) : 2 ≤ Window.zone w := by
  have := g.wide
  exact Nat.le_self_pow (by omega : 65536*w≠0) _

theorem LargeAt.cut (g : LargeAt n w) :
    2^(400*w)*(Window.zone w)^(400*w) ≤ start (spanT n) 1 := by
  let v := 400*w+65536*w*(400*w)
  have hw := g.wide
  have h₁ : (v+2)*2 ≤ bits n-1 := by
    have h := g.low
    unfold v
    have h' : (400*w+65536*w*(400*w)+2)*2+1 ≤ bits n := by nlinarith
    omega
  have h₂ := (Nat.pow_le_pow_right (by decide : 0<2) h₁).trans (bits_low n)
  have h₃ : 2^(v+2) ≤ spanT n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [← pow_mul]
    exact h₂.trans (Nat.sqrt_lt'.mp (Nat.lt_succ_self (8*n+1).sqrt)).le
  rw [Window.zone,← pow_mul,← pow_add]
  change 2^v ≤ _
  rw [pow_add] at h₃
  have hp : 0 < 2^v := by positivity
  unfold start
  omega

theorem LargeAt.zone_start (g : LargeAt n w) : Window.zone w ≤ start (spanT n) 1 := by
  have := g.wide
  exact (Nat.le_self_pow (by omega : 400*w≠0) _).trans
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans g.cut)

theorem LargeAt.top (g : LargeAt n w) : 2*spanT n ≤ 2^(bits n+1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ ((Majority.span_upper g.big).trans (Majority.precision _))

theorem seed_floor (hw : 64≤w) : 1/(2:ℝ)^(20*w) ≤ scaleUp w := by
  have hv : (1:ℝ)<zone w := by
    exact_mod_cast (Nat.le_self_pow (by omega : 65536*w≠0) 2 : 1<zone w)
  have hl : Real.log (zone w) ≤ 2^(16+w) := by
    rw [zone,Nat.cast_pow,Real.log_pow,pow_add]
    push_cast
    have ht : (w:ℝ)≤2^w := by exact_mod_cast (Nat.lt_two_pow_self (n:=w)).le
    have h := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show (0:ℝ)≤65536*w by positivity)
    linarith
  have hh := Real.log_le_log (Real.log_pos hv) hl
  rw [Real.log_pow] at hh
  push_cast at hh
  rw [scaleUp,seed,le_div_iff₀ (by norm_num),← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by norm_num),Real.log_div (by norm_num) (by positivity),
    Real.log_one,Real.log_pow,show (8:ℝ)=2^3 by norm_num,Real.log_pow]
  push_cast
  have h : (64:ℝ)≤w := by exact_mod_cast hw
  nlinarith only [hh,Real.log_two_gt_d9,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

end
end A262954.Window
