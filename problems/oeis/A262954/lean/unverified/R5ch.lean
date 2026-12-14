import R5cg
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

def startAt (r : ℕ) := r^140

theorem Setup.begin_le (h : Setup Y r) : Y ≤ startAt r :=
  h.order.trans (Nat.le_self_pow (by decide : 140 ≠ 0) r)

theorem Setup.end_le (h : Setup Y r) : startAt r ≤ bridge r :=
  Nat.pow_le_pow_right h.rpos (by decide : 140 ≤ 210)

theorem Setup.cpos (h : Setup Y r) : 0 < coeff Y :=
  coeff_pos (by linarith only [log_huge h.large])

theorem Setup.scale (h : Setup Y r) :
    coeff Y * B (startAt r) ≤ 141*Real.log r := by
  have he := scale_hi h.pos h.large h.begin_le
  rw [startAt,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he
  rw [startAt]
  linarith only [he,h.rlog]

theorem Setup.exact_scale (h : Setup Y r) :
    coeff Y * B (startAt r) ≤ 140.14*Real.log r := by
  have he := scale_hi h.pos h.large h.begin_le
  rw [startAt,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he
  rw [startAt]
  linarith only [he]

theorem Setup.polynomial (g₀ : Setup Y r) (j m : ℕ)
    (hj : start h ≤ j) (hu : j ≤ 200) (hm : 0 < m)
    (hx : (j:ℝ)*140.14 ≤ 25*m) (hy : node h j * 140.14 ≤ x*m) :
    ∃ G, Fence h (startAt r) ((r:ℝ)^(m+1)) (fun _ => x/B (startAt r)) G := by
  let W := (m:ℝ)*Real.log r
  have hp : 0 < W := mul_pos (by exact_mod_cast hm) g₀.rlog
  have hv : j ≤ Linear.level (coeff Y) (startAt r) W := by
    rw [Linear.level,le_div_iff₀ (B_pos _),le_div_iff₀ g₀.cpos]
    unfold W
    linarith only [mul_le_mul_of_nonneg_left g₀.exact_scale
      (Nat.cast_nonneg (α:=ℝ) j),mul_le_mul_of_nonneg_right hx g₀.rlog.le]
  have hc : Can h Y (startAt r) W := ⟨g₀.pos,g₀.large,g₀.begin_le,
    le_trans (by exact_mod_cast hj) hv⟩
  apply (Formula.fromCan hc).weaken
  · rw [reach,pow_succ']
    simp only [W,Real.exp_nat_mul,Real.exp_log (by exact_mod_cast g₀.rpos : 0 < (r:ℝ))]
    exact mul_le_mul_of_nonneg_right g₀.fits (by positivity)
  have ht := profile_anti (h:=h) (by exact_mod_cast hj) hv
  rw [profile_nat h hu] at ht
  rw [allowance,le_div_iff₀ (B_pos _),mul_assoc,div_mul_eq_mul_div]
  apply (mul_le_mul_of_nonneg_right ht
    (div_nonneg (mul_pos g₀.cpos (B_pos _)).le hp.le)).trans
  rw [← mul_div_assoc,div_le_iff₀ hp]
  unfold W
  linarith only [mul_le_mul_of_nonneg_left g₀.exact_scale (node_nn h j),
    mul_le_mul_of_nonneg_right hy g₀.rlog.le]

def Limit (h : Bool) (r m : ℕ) (x : ℝ) (G : Finset (Finset ℕ)) :=
  Fence h (startAt r) ((r:ℝ)^m) (fun _ => x/B (startAt r)) G

theorem Setup.both (g₀ : Setup Y r) :
    (∃ G, Limit false r 418 0.23 G) ∧ (∃ E, Limit true r 208 1.57 E) := by
  constructor
  · apply g₀.polynomial 74 417 (by decide) (by decide) (by decide) (by norm_num)
    have hv : val false 74 = 66304629 := by decide +kernel
    norm_num [node,hv]
  apply g₀.polynomial 36 207 (by decide) (by decide) (by decide) (by norm_num)
  have hv : val true 36 = 225000000 := by decide +kernel
  norm_num [node,hv]

end
end LastPair


end A262954
