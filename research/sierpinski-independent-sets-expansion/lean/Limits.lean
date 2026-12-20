import Moments

noncomputable section
namespace Gasket
open Real Filter Topology Finset

def t (n : ℕ) := (√(n : ℝ))⁻¹
def r (n : ℕ) := t n * exp (-t n / 2)

lemma t_pos {n : ℕ} (hn : 0 < n) : 0 < t n := by unfold t; positivity
lemma r_pos {n : ℕ} (hn : 0 < n) : 0 < r n := mul_pos (t_pos hn) (exp_pos _)

lemma nt {n : ℕ} (hn : 0 < n) : (n:ℝ) * (t n)^2 = 1 := by
  rw [t, inv_pow, sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

lemma rsq (n : ℕ) : (r n)^2 = (t n)^2 * exp (-t n) := by
  rw [r, mul_pow, sq (exp _), ← Real.exp_add]
  ring_nf

lemma nrsq {n : ℕ} (hn : 0 < n) : (n:ℝ) * (r n)^2 = exp (-t n) := by
  rw [rsq, ← mul_assoc, nt hn, one_mul]

lemma nrsq_le {n : ℕ} (hn : 0 < n) : (n:ℝ) * (r n)^2 ≤ 1 := by
  rw [nrsq hn, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (t_pos hn).le

lemma t_lim : Tendsto t atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

lemma e_lim : Tendsto (fun n => exp (-t n)) atTop (𝓝 1) := by
  simpa using t_lim.neg.rexp

lemma r_lim : Tendsto r atTop (𝓝 0) := by
  unfold r
  simpa [r] using t_lim.mul (t_lim.neg.div_const 2).rexp

lemma mu_lim : Tendsto (fun n : ℕ => (n:ℝ) * prob (r n)) atTop (𝓝 1) := by
  have h := e_lim.div ((r_lim.pow 2).const_add 1) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Pi.div_apply, prob, mul_div_assoc', nrsq hn]

lemma quad_lim : Tendsto (fun n : ℕ => (n:ℝ) * quad n (r n) 0 ((t n)^2/2))
    atTop (𝓝 1) := by
  have hp : Tendsto (fun n => prob (r n)) atTop (𝓝 0) := by
    unfold prob
    simpa [Pi.div_def] using (r_lim.pow 2).div ((r_lim.pow 2).const_add 1) (by norm_num)
  have h := (mu_lim.add (mu_lim.mul (mu_lim.sub hp))).div_const 2
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold quad
  linear_combination
    (-(n:ℝ)*prob (r n)/2 - (n:ℝ)*((n:ℝ)-1)*prob (r n)^2/2) * nt hn

lemma exp_err : Tendsto (fun n : ℕ => (n:ℝ) * (exp (-t n) - (1-t n+(t n)^2/2)))
    atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ t_lim
  filter_upwards [eventually_gt_atTop (0:ℕ), t_lim.eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with n hn hs
  have ht := t_pos hn
  have h := Real.exp_bound (x := -t n) (by simpa [abs_of_pos ht] using hs.le) (n:=3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos ht] at h
  rw [Function.comp_apply, abs_mul, abs_of_pos (by positivity : 0 < (n:ℝ))]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h)
    (by positivity : 0 ≤ (n:ℝ))) ?_
  · congr 1
  · nlinarith [congrArg (fun x : ℝ => x * t n) (nt hn)]

lemma log_err : Tendsto (fun n : ℕ => (n:ℝ)^2 *
    (log (1+(r n)^2) - (r n)^2 + ((r n)^2)^2/2)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := (r_lim.pow 2).const_mul 2
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (r_lim.pow 2).eventually_lt_const (by norm_num : (0:ℝ)^2<1/2)] with n hn hs
  have hx : |-(r n)^2| < 1 := by
    rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 2
  norm_num [Finset.sum_range_succ, abs_of_nonneg (sq_nonneg (n:ℝ))] at h
  rw [Function.comp_apply, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (sq_nonneg _)) ?_
  · congr 1
    ring
  · rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    have h₁ := pow_le_one₀ (by positivity) (nrsq_le hn) (n:=2)
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (r n)),
       mul_le_mul_of_nonneg_right hs.le (sq_nonneg (r n))]

lemma odds_lim : Tendsto (fun n : ℕ => (n:ℝ) * (n*log (1+(r n)^2) - (1-t n)))
    atTop (𝓝 0) := by
  have h := (log_err.add exp_err).add (((e_lim.pow 2).const_sub 1).div_const 2)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [← nrsq hn]
  linear_combination (-1/2:ℝ) * nt hn

end Gasket
#print axioms Gasket.quad_lim
#print axioms Gasket.odds_lim
