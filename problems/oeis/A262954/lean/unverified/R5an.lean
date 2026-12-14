import R5am
open OMA.S_oeis_a262954
namespace A262954
namespace Calibrated
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}
open Progressions (Plan Can Test reach initial factor quota prediction)
open RootMoment (drift interval slice recips)
set_option exponentiation.threshold 65000
set_option maxRecDepth 4000

theorem SetUp.pay (g₀ : SetUp Y r) (hx : 0 < x) (hw : x*Real.log r ≤ W)
    (hj : start h ≤ j) (hu : j ≤ 200) (hv : j ≤ Linear.level (coeff Y) N W) :
    allowance h (coeff Y) N W*B (last r) ≤ 1001*node h j / x := by
  have hp := (mul_pos hx g₀.lpos).trans_le hw
  have ht := profile_anti (h:=h) (by exact_mod_cast hj) hv
  rw [profile_nat h hu] at ht
  have he := profile_nn ((by exact_mod_cast hj : (start h:ℝ) ≤ j).trans hv)
  have ha : coeff Y * B (last r) / W ≤ 1001/x := by
    rw [div_le_div_iff₀ hp hx]
    linarith only [mul_le_mul_of_nonneg_right g₀.scale hx.le,hw]
  rw [allowance,mul_assoc,div_mul_eq_mul_div]
  exact (mul_le_mul ht ha (div_nonneg (mul_pos g₀.cpos (B_pos _)).le hp.le)
    (node_nn h j)).trans_eq (by ring)

theorem SetUp.pay_first (g₀ : SetUp Y r) (h : Bool) :
    allowance h (coeff Y) (first r) (W₀ r)*B (last r) ≤ basic h :=
  g₀.pay (by norm_num) le_rfl (le_trans (start_small h) (by decide)) (by decide)
    (by simpa using g₀.first_level)

theorem SetUp.pay_next (g₀ : SetUp Y r) (h : Bool) (hi : i < 10) (hp : p ∈ band r i) :
    Progressions.line h Y (W₀ r) n p * B (last r) ≤
      rate n p * (1001*node (!h) (jAt i-25)/denom i) := by
  have hn : start (!h) ≤ jAt i-25 := by have := start_small (!h); have := j_low i; omega
  have hu : jAt i-25 ≤ 200 := by have := j_high hi.le; omega
  have hw : (denom i:ℝ)*Real.log r ≤ W₀ r - Real.log p := by
    rw [denom,Nat.cast_sub (by have := d_high i; omega : dAt i ≤ 3604),Nat.cast_ofNat,W₀]
    linarith only [(g₀.band_bounds hi hp).2]
  rw [Progressions.line,mul_assoc]
  exact mul_le_mul_of_nonneg_left (g₀.pay (by exact_mod_cast denom_gt i) hw hn hu
    (g₀.next_level hi hp)) (Moments.rate_pos n p)

def Mild (n r : ℕ) := ∀ i < 10, ∑ p ∈ band r i, rate n p ≤ expected i

theorem SetUp.pay_band (g₀ : SetUp Y r) (h : Bool) (hi : i < 10) (hm : Mild n r) :
    (∑ p ∈ band r i, Progressions.line h Y (W₀ r) n p)*B (last r) ≤ price h i := by
  rw [sum_mul]
  apply (sum_le_sum fun p hp => g₀.pay_next (n:=n) h hi hp).trans
  rw [← sum_mul,price,mul_comm _ (expected i)]
  exact mul_le_mul_of_nonneg_right (hm i hi) (div_nonneg
    (mul_nonneg (by norm_num) (node_nn ..)) (Nat.cast_nonneg _))


theorem SetUp.split (g₀ : SetUp Y r) (f : ℕ → ℝ) (i : ℕ) :
    ∑ p ∈ pool (cutAt r i) (last r), f p =
      ∑ j ∈ range i, ∑ p ∈ band r j, f p := by
  induction i with
  | zero => simp only [cut_zero,Uniform.pool_sdiff,sdiff_self,range_zero]; rfl
  | succ i ih =>
    have hd := d_order (Nat.le_succ i)
    rw [sum_range_succ,← ih,add_comm (∑ p ∈ pool (cutAt r i) (last r), f p)]
    exact RootMoment.split_inter g₀.pos hd (d_high i) f

theorem SetUp.factor_bound (g₀ : SetUp Y r) (h : Bool) (hm : Mild n r) :
    factor h Y (first r) (last r) (W₀ r) n ≤ 0.041 := by
  have he := g₀.split (Progressions.line h Y (W₀ r) n) 10
  rw [cut_ten] at he
  rw [factor,Progressions.compound,he,add_mul,sum_mul]
  exact (add_le_add (g₀.pay_first h)
    (sum_le_sum fun _ hi => g₀.pay_band h (mem_range.mp hi) hm)).trans (combined h)

end
end Calibrated



end A262954
