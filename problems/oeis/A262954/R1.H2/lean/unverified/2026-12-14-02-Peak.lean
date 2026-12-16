import VoteDerivative
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def peak (m : ℕ) := steep m (1/2)

theorem peak_formula (m : ℕ) :
    peak m = 2*((1/4:ℝ)^m*(m.centralBinom*(2*(m:ℝ)+1))) := by
  unfold peak steep N Nat.centralBinom
  push_cast
  ring

theorem peak_rec (m : ℕ) :
    (2*(m:ℝ)+2)*peak (m+1)=(2*(m:ℝ)+3)*peak m := by
  have hc : (↑m+1:ℝ)*(m+1).centralBinom = 2*(2*(m:ℝ)+1)*m.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  rw [peak_formula,peak_formula,pow_succ,Nat.cast_add,Nat.cast_one]
  linear_combination ((1/4:ℝ)^m*(2*(m:ℝ)+3)) * hc

theorem peak_bound (m : ℕ) : 3*peak m^2 ≤ 12+16*(m:ℝ) := by
  induction m with
  | zero => norm_num [peak_formula,Nat.centralBinom]
  | succ m ih =>
    have hh := mul_le_mul_of_nonneg_left ih (sq_nonneg (2*(m:ℝ)+3))
    rw [← mul_assoc,mul_right_comm _ 3,← mul_pow,← peak_rec] at hh
    rw [Nat.cast_add,Nat.cast_one]
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(2*(m:ℝ)+2)^2 by positivity)
    linarith only [hh]

theorem steep_nonneg (hu : 0≤u) (hu' : u≤1) (m : ℕ) : 0 ≤ steep m u := by
  unfold steep
  have : 0≤1-u := by linarith
  positivity

theorem steep_le (hu : 0≤u) (hu' : u≤1)
    (h : u*(1-u) ≤ v*(1-v)) (m : ℕ) : steep m u ≤ steep m v := by
  have : 0 ≤ u*(1-u) := mul_nonneg hu (by linarith)
  unfold steep
  gcongr

theorem steep_peak (hu : 0≤u) (hu' : u≤1) (m : ℕ) : steep m u ≤ peak m :=
  steep_le hu hu' (by nlinarith [sq_nonneg (u-1/2)]) m

theorem peak_nn (m : ℕ) : 0 ≤ peak m := steep_nonneg (by norm_num) (by norm_num) m

end
end A262954.Wide
