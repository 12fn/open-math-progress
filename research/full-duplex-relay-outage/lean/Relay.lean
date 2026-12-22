import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Relay
open Real

set_option maxHeartbeats 800000

private theorem scale (x l u a b : ℝ)
    (hl : 0 ≤ l) (hx : l ≤ exp (x / 32) ∧ exp (x / 32) ≤ u)
    (ha : a ≤ l ^ 32) (hb : u ^ 32 ≤ b) : a ≤ exp x ∧ exp x ≤ b := by
  have h : exp x = exp (x / 32) ^ 32 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [h]
  exact ⟨ha.trans (pow_le_pow_left₀ hl hx.1 _),
    (pow_le_pow_left₀ (exp_pos _).le hx.2 _).trans hb⟩

private theorem e1 :
    57 / 10^9 ≤ exp (-50 / 3) ∧ exp (-50 / 3) ≤ 58 / 10^9 := by
  refine scale _ (594025318 / 10^9) (594025323 / 10^9) _ _ (by norm_num) ?_
    (by norm_num) (by norm_num)
  have h := abs_le.mp (Real.exp_bound (x := -50 / 3 / 32) (by norm_num)
    (n := 12) (by decide +kernel))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem e2 :
    5165358 / 10^9 ≤ exp (-1585 / 301) ∧ exp (-1585 / 301) ≤ 5165360 / 10^9 := by
  refine scale _ (848270549 / 10^9) (848270554 / 10^9) _ _ (by norm_num) ?_
    (by norm_num) (by norm_num)
  have h := abs_le.mp (Real.exp_bound (x := -1585 / 301 / 32) (by norm_num)
    (n := 12) (by decide +kernel))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem e3 :
    790490 / 10^9 ≤ exp (-50 / 7) ∧ exp (-50 / 7) ≤ 790491 / 10^9 := by
  refine scale _ (799943412 / 10^9) (799943417 / 10^9) _ _ (by norm_num) ?_
    (by norm_num) (by norm_num)
  have h := abs_le.mp (Real.exp_bound (x := -50 / 7 / 32) (by norm_num)
    (n := 12) (by decide +kernel))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem e4 :
    86362 / 10^9 ≤ exp (-3565 / 381) ∧ exp (-3565 / 381) ≤ 86363 / 10^9 := by
  refine scale _ (746466261 / 10^9) (746466266 / 10^9) _ _ (by norm_num) ?_
    (by norm_num) (by norm_num)
  have h := abs_le.mp (Real.exp_bound (x := -3565 / 381 / 32) (by norm_num)
    (n := 12) (by decide +kernel))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem e5 :
    3865919 / 10^9 ≤ exp (-50 / 9) ∧ exp (-50 / 9) ≤ 3865921 / 10^9 := by
  refine scale _ (840623741 / 10^9) (840623746 / 10^9) _ _ (by norm_num) ?_
    (by norm_num) (by norm_num)
  have h := abs_le.mp (Real.exp_bound (x := -50 / 9 / 32) (by norm_num)
    (n := 12) (by decide +kernel))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem e6 :
    0 / 10^9 ≤ exp (-4555 / 169) ∧ exp (-4555 / 169) ≤ 1 / 10^9 := by
  refine scale _ (430731344 / 10^9) (430731349 / 10^9) _ _ (by norm_num) ?_
    (by norm_num) (by norm_num)
  have h := abs_le.mp (Real.exp_bound (x := -4555 / 169 / 32) (by norm_num)
    (n := 12) (by decide +kernel))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

noncomputable def sr (q : ℝ) := 100 * q / (1 + (1 - q))
noncomputable def weight (q : ℝ) := 2 * (1 - q) * (sr q - 5) / (1 + sr q)

noncomputable def sinr (q x y : ℝ) :=
  (sr q * (2 * (1 - q) * y) + q * x * sr q + q * x) /
    (1 + sr q + 2 * (1 - q) * y)

theorem success_iff {q x y : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hy : 0 ≤ y) :
    5 ≤ sinr q x y ↔ 5 ≤ q * x + weight q * y := by
  obtain ⟨h0,h1⟩ := hq
  have hu := sub_nonneg.mpr h1
  have hs : 0 ≤ sr q := by unfold sr; positivity
  unfold sinr weight
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, ← sub_le_iff_le_add' (b := q * x),
      le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

noncomputable def branch (q : ℝ) := 1 - (q * exp (-5 / q) - weight q * exp (-5 / weight q)) /
    (q - weight q)

noncomputable def cdf (q : ℝ) :=
  if q = 0 then 1
  else if weight q ≤ 0 then 1 - q * exp (-5 / q) / (q - weight q)
  else if q = weight q then 1 - (1 + 5 / q) * exp (-5 / q)
  else branch q

theorem point3 :
    992448 / 10^6 < cdf (3/10) ∧ cdf (3/10) < 992449 / 10^6 := by
  norm_num [cdf, branch, weight, sr]
  constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2]

theorem point7 :
    996937 / 10^6 < cdf (7/10) ∧ cdf (7/10) < 996938 / 10^6 := by
  norm_num [cdf, branch, weight, sr]
  constructor <;> linarith only [e3.1, e3.2, e4.1, e4.2]

theorem point9 :
    995130 / 10^6 < cdf (9/10) ∧ cdf (9/10) < 995131 / 10^6 := by
  norm_num [cdf, branch, weight, sr]
  constructor <;> linarith only [e5.1, e5.2, e6.1, e6.2]

theorem counterexample : ¬ QuasiconvexOn ℝ (Set.Icc (0 : ℝ) 1) cdf := by
  intro h
  have hmax := (quasiconvexOn_iff_le_max.mp h).2
  have bad := hmax
    (x := 3/10) (by norm_num) (y := 9/10) (by norm_num)
    (a := 1/3) (b := 2/3) (by norm_num) (by norm_num) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, show (1:ℝ)/3*(3/10)+2/3*(9/10) = 7/10 by norm_num] at bad
  exact (not_lt_of_ge bad) (max_lt (by linarith [point3.2, point7.1])
    (by linarith [point9.2, point7.1]))

#print axioms success_iff
#print axioms counterexample

-- Equation (14) after normalizing the relay variable to unit mean and
-- omitting the zero integrand beyond 5 / z in the positive-weight case.
noncomputable def integralCDF (m z : ℝ) :=
  ∫ y in (0:ℝ)..(5 / z), (1 - exp ((z*y - 5)/m)) * exp (-y)

theorem evaluate {m z : ℝ} (hm : 0 < m) (hz : 0 < z) (hne : m ≠ z) :
    integralCDF m z = 1 - (m * exp (-5/m) - z * exp (-5/z)) / (m-z) := by
  have hc : z/m - 1 ≠ 0 := sub_ne_zero.mpr (by
    intro h
    have hz' := (div_eq_iff hm.ne').mp h
    rw [one_mul] at hz'
    exact hne hz'.symm)
  have form : (fun y : ℝ => (1 - exp ((z*y - 5)/m)) * exp (-y)) =
      fun y => exp ((-1)*y) - exp (-5/m) * exp ((z/m - 1)*y) := by
    funext y
    rw [sub_mul, one_mul, neg_one_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  unfold integralCDF
  rw [form, intervalIntegral.integral_sub
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp (by norm_num : (-1:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_left exp hc, integral_exp, integral_exp,
    smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, exp_zero, neg_one_mul, ← neg_div]
  have he : exp (-5/m) * exp ((z/m - 1)*(5/z)) = exp (-5/z) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [← mul_assoc, mul_comm (exp (-5/m)), mul_assoc, mul_sub (exp (-5/m)), he]
  have hne' := sub_ne_zero.mpr hne
  rw [show (z/m - 1)⁻¹ = -m / (m-z) by field_simp; ring]
  field_simp
  ring

#print axioms evaluate

theorem integral_counterexample (F : ℝ → ℝ)
    (hf : ∀ q ∈ Set.Ioo (0:ℝ) 1, 0 < weight q → F q = integralCDF q (weight q)) :
    ¬ QuasiconvexOn ℝ (Set.Icc (0 : ℝ) 1) F := by
  have agree (q : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1) (hz : 0 < weight q)
      (hne : q ≠ weight q) : F q = cdf q := by
    rw [hf q hq hz, evaluate hq.1 hz hne]
    simp [cdf, branch, hq.1.ne', not_le.mpr hz, hne]
  intro h
  have hmax := (quasiconvexOn_iff_le_max.mp h).2
  have bad := hmax
    (x := 3/10) (by norm_num) (y := 9/10) (by norm_num)
    (a := 1/3) (b := 2/3) (by norm_num) (by norm_num) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, show (1:ℝ)/3*(3/10)+2/3*(9/10) = 7/10 by norm_num,
    agree (3/10) (by norm_num) (by norm_num [weight, sr]) (by norm_num [weight, sr]),
    agree (7/10) (by norm_num) (by norm_num [weight, sr]) (by norm_num [weight, sr]),
    agree (9/10) (by norm_num) (by norm_num [weight, sr]) (by norm_num [weight, sr])] at bad
  exact (not_lt_of_ge bad) (max_lt (by linarith [point3.2, point7.1])
    (by linarith [point9.2, point7.1]))

#print axioms integral_counterexample

namespace Low

-- Multiply both coefficients and the threshold by five to reuse integralCDF.
noncomputable def sr (q : ℝ) := 1000 * q / (2 - q)
noncomputable def z (q : ℝ) := 100199 / 100000 * (1 - q) * (sr q - 1) / (1 + sr q)
noncomputable def F (q : ℝ) := integralCDF (500*q) (5*z q)

private theorem small {x : ℝ} (hx : x ≤ -80) : 0 ≤ exp x ∧ exp x ≤ 1 / 10^15 := by
  have h : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine ⟨(exp_pos x).le, (exp_le_exp.mpr hx).trans ?_⟩
  rw [Real.exp_neg, show (80:ℝ) = ↑(80:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^15)
    (le_trans (by norm_num : (10:ℝ)^15 ≤ 2^80)
      (pow_le_pow_left₀ (by norm_num) h 80)))

private theorem relay :
    205 / 10^11 ≤ exp (-38042000000 / 1901676821) ∧
      exp (-38042000000 / 1901676821) ≤ 206 / 10^11 := by
  refine scale _ (53518698 / 10^8) (535187 / 10^6) _ _ (by norm_num) ?_
    (by norm_num) (by norm_num)
  have h := abs_le.mp (Real.exp_bound (x := -38042000000 / 1901676821 / 32) (by norm_num)
    (n := 12) (by decide +kernel))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

theorem bounds1 :
    9950145068 / 10^12 < F (19/20) ∧ F (19/20) < 9950145069 / 10^12 := by
  have hd : 989528891991261 / 10^15 ≤ exp (-1 / 95) ∧ exp (-1 / 95) ≤ 989528891991262 / 10^15 := by
    have h := abs_le.mp (Real.exp_bound (x := -1 / 95) (by norm_num)
      (n := 8) (by decide +kernel))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    constructor <;> linarith
  have hr := relay
  unfold F
  rw [evaluate (by norm_num) (by norm_num [z, sr]) (by norm_num [z, sr])]
  norm_num [z, sr] at hd hr ⊢
  constructor <;> linarith only [hd.1, hd.2, hr.1, hr.2]

theorem bounds2 :
    9950166438 / 10^12 < F (99/100) ∧ F (99/100) < 9950166439 / 10^12 := by
  have hd : 989949833766045 / 10^15 ≤ exp (-1 / 99) ∧ exp (-1 / 99) ≤ 989949833766046 / 10^15 := by
    have h := abs_le.mp (Real.exp_bound (x := -1 / 99) (by norm_num)
      (n := 8) (by decide +kernel))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    constructor <;> linarith
  have hr := small (x := -991010000000 / 9909580901) (by norm_num)
  unfold F
  rw [evaluate (by norm_num) (by norm_num [z, sr]) (by norm_num [z, sr])]
  norm_num [z, sr] at hd hr ⊢
  constructor <;> linarith only [hd.1, hd.2, hr.1, hr.2]

theorem bounds3 :
    9950166359 / 10^12 < F (999/1000) ∧ F (999/1000) < 9950166360 / 10^12 := by
  have hd : 990039923390023 / 10^15 ≤ exp (-10 / 999) ∧ exp (-10 / 999) ≤ 990039923390024 / 10^15 := by
    have h := abs_le.mp (Real.exp_bound (x := -10 / 999) (by norm_num)
      (n := 8) (by decide +kernel))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    constructor <;> linarith
  have hr := small (x := -100000100000000 / 99998501801) (by norm_num)
  unfold F
  rw [evaluate (by norm_num) (by norm_num [z, sr]) (by norm_num [z, sr])]
  norm_num [z, sr] at hd hr ⊢
  constructor <;> linarith only [hd.1, hd.2, hr.1, hr.2]

theorem violation :
    max (F (19/20)) (F (999/1000)) < F (99/100) ∧ F (99/100) < 1/100 := by
  exact ⟨max_lt (by linarith [bounds1.2, bounds2.1]) (by linarith [bounds3.2, bounds2.1]),
    by linarith [bounds2.2]⟩

#print axioms violation
#print axioms bounds1
#print axioms bounds2
#print axioms bounds3
end Low

/-! The equal-gain example `C = 10^4, D = B = 1, T = 2`. Both coefficients and the
threshold are multiplied by `5/2` to reuse `integralCDF`. -/
namespace Equal

noncomputable def sr (q : ℝ) := 10000 * q / (2 - q)
noncomputable def z (q : ℝ) := (1 - q) * (sr q - 2) / (1 + sr q)
noncomputable def F (q : ℝ) := integralCDF (5/2 * q) (5/2 * z q)

private theorem a1 :
    4539992 / 10^11 ≤ exp (-10) ∧ exp (-10) ≤ 4539993 / 10^11 := by
  refine scale _ (73161562894644 / 10^14) (73161562894684 / 10^14) _ _ (by norm_num) ?_
    (by norm_num) (by norm_num)
  have h := abs_le.mp (Real.exp_bound (x := -10 / 32) (by norm_num)
    (n := 12) (by decide +kernel))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem b1 :
    8153179827 / 10^11 ≤ exp (-50045 / 19964) ∧ exp (-50045 / 19964) ≤ 8153179828 / 10^11 := by
  refine scale _ (92465339678093 / 10^14) (92465339678133 / 10^14) _ _ (by norm_num) ?_
    (by norm_num) (by norm_num)
  have h := abs_le.mp (Real.exp_bound (x := -50045 / 19964 / 32) (by norm_num)
    (n := 12) (by decide +kernel))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem a2 :
    1831563888 / 10^11 ≤ exp (-4) ∧ exp (-4) ≤ 1831563889 / 10^11 := by
  refine scale _ (88249690258439 / 10^14) (88249690258479 / 10^14) _ _ (by norm_num) ?_
    (by norm_num) (by norm_num)
  have h := abs_le.mp (Real.exp_bound (x := -4 / 32) (by norm_num)
    (n := 12) (by decide +kernel))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem b2 :
    1824978168 / 10^11 ≤ exp (-20006 / 4997) ∧ exp (-20006 / 4997) ≤ 1824978169 / 10^11 := by
  refine scale _ (88239756766959 / 10^14) (88239756766999 / 10^14) _ _ (by norm_num) ?_
    (by norm_num) (by norm_num)
  have h := abs_le.mp (Real.exp_bound (x := -20006 / 4997 / 32) (by norm_num)
    (n := 12) (by decide +kernel))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem a3 :
    12181361383 / 10^11 ≤ exp (-40 / 19) ∧ exp (-40 / 19) ≤ 12181361384 / 10^11 := by
  refine scale _ (93632796522011 / 10^14) (93632796522051 / 10^14) _ _ (by norm_num) ?_
    (by norm_num) (by norm_num)
  have h := abs_le.mp (Real.exp_bound (x := -40 / 19 / 32) (by norm_num)
    (n := 12) (by decide +kernel))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem b3 :
    0 ≤ exp (-3800420 / 94979) ∧ exp (-3800420 / 94979) ≤ 1 / 10^12 := by
  have h : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine ⟨(exp_pos _).le,
    (exp_le_exp.mpr (by norm_num : (-3800420 / 94979 : ℝ) ≤ -40)).trans ?_⟩
  rw [Real.exp_neg, show (40:ℝ) = ↑(40:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^12)
    (le_trans (by norm_num : (10:ℝ)^12 ≤ 2^40)
      (pow_le_pow_left₀ (by norm_num) h 40)))

theorem bounds1 : 891 / 1000 < F (1/5) ∧ F (1/5) < 892 / 1000 := by
  have h1 := a1
  have h2 := b1
  unfold F
  rw [evaluate (by norm_num) (by norm_num [z, sr]) (by norm_num [z, sr])]
  norm_num [z, sr] at h1 h2 ⊢
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

theorem bounds2 : 908 / 1000 < F (1/2) ∧ F (1/2) < 909 / 1000 := by
  have h1 := a2
  have h2 := b2
  unfold F
  rw [evaluate (by norm_num) (by norm_num [z, sr]) (by norm_num [z, sr])]
  norm_num [z, sr] at h1 h2 ⊢
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

theorem bounds3 : 871 / 1000 < F (19/20) ∧ F (19/20) < 872 / 1000 := by
  have h1 := a3
  have h2 := b3
  unfold F
  rw [evaluate (by norm_num) (by norm_num [z, sr]) (by norm_num [z, sr])]
  norm_num [z, sr] at h1 h2 ⊢
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- Any function that agrees with the outage integral at the interior shares where
the relay coefficient is positive fails to be quasiconvex on the unit interval. -/
theorem not_quasiconvex (G : ℝ → ℝ)
    (hG : ∀ q ∈ Set.Ioo (0:ℝ) 1, 0 < z q → G q = F q) :
    ¬ QuasiconvexOn ℝ (Set.Icc (0 : ℝ) 1) G := by
  intro h
  have hmax := (quasiconvexOn_iff_le_max.mp h).2
  have bad := hmax
    (x := 1/5) (by norm_num) (y := 19/20) (by norm_num)
    (a := 3/5) (b := 2/5) (by norm_num) (by norm_num) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, show (3:ℝ)/5*(1/5)+2/5*(19/20) = 1/2 by norm_num,
    hG (1/5) (by norm_num) (by norm_num [z, sr]),
    hG (1/2) (by norm_num) (by norm_num [z, sr]),
    hG (19/20) (by norm_num) (by norm_num [z, sr])] at bad
  exact (not_lt_of_ge bad) (max_lt (by linarith [bounds1.2, bounds2.1])
    (by linarith [bounds3.2, bounds2.1]))

#print axioms bounds1
#print axioms bounds2
#print axioms bounds3
#print axioms not_quasiconvex
end Equal

end Relay
