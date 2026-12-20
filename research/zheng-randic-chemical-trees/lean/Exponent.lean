import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Analytic part. All exponents here are t = -α. -/
noncomputable section
open Real Set Filter Topology
namespace Randic

def U (t : ℝ) := (2 : ℝ) ^ t
def W (t : ℝ) := (2/3 : ℝ) ^ t
def V (t : ℝ) := (1/2 : ℝ) ^ t
def A (t : ℝ) := U t + 2 * W t + (1/3 : ℝ)^t - V t - 3
def B (t : ℝ) := 2 * U t + 2 * V t + (1/4 : ℝ)^t - 5
def C (t : ℝ) := U t + W t + (4/9 : ℝ)^t - 3
def F (t : ℝ) := 4 * U t + 4 * W t + 2 * (1/3 : ℝ)^t + (1/4 : ℝ)^t - 11

lemma F_eq (t : ℝ) : F t = 2 * A t + B t := by unfold F A B; ring

lemma A_eq (t : ℝ) : A t = U t - 1 - 3 * (1 - W t) + (1 - W t) * (1 - V t) := by
  have h : (1/3 : ℝ)^t = W t * V t := by
    unfold W V
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  unfold A
  rw [h]; ring

lemma B_eq (t : ℝ) : B t = 2 * (U t - 1) - 4 * (1 - V t) + (1 - V t)^2 := by
  have h : (1/4 : ℝ)^t = V t * V t := by
    unfold V
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  unfold B
  rw [h]; ring

lemma C_eq (t : ℝ) : C t = U t - 1 - 3 * (1 - W t) + (1 - W t)^2 := by
  have h : (4/9 : ℝ)^t = W t * W t := by
    unfold W
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  unfold C
  rw [h]; ring

lemma weights {t : ℝ} (ht : 0 < t) :
    0 < V t ∧ V t < W t ∧ W t < 1 ∧ 1 < U t :=
  ⟨Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_rpow (by norm_num) (by norm_num) ht,
   Real.rpow_lt_one (by norm_num) (by norm_num) ht, Real.one_lt_rpow (by norm_num) ht⟩

/-- Strict slope comparison from zero. -/
lemma slope {s t x : ℝ} (hs : 0 < s) (hst : s < t) (hx : 0 < x) (hne : x ≠ 1) :
    t * (x^s - 1) < s * (x^t - 1) := by
  have ht : 0 < t := hs.trans hst
  have h0 : log x * t ≠ 0 := mul_ne_zero (log_ne_zero_of_pos_of_ne_one hx hne) ht.ne'
  have h := strictConvexOn_exp.2 (mem_univ _) (mem_univ _) h0
    (div_pos hs ht) (div_pos (sub_pos.mpr hst) ht)
    (by rw [← add_div]; field_simp; ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  rw [show s / t * (log x * t) = log x * s by field_simp] at h
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
  field_simp at h
  linarith

lemma F_slope {s t : ℝ} (hs : 0 < s) (hst : s < t) : t * F s < s * F t := by
  unfold F U W
  linarith only [slope (x:=2) hs hst (by norm_num) (by norm_num),
    slope (x:=2/3) hs hst (by norm_num) (by norm_num),
    slope (x:=1/3) hs hst (by norm_num) (by norm_num),
    slope (x:=1/4) hs hst (by norm_num) (by norm_num)]

lemma ratPow {x : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0) :
    (x ^ ((m : ℝ) / n)) ^ n = x ^ m := by
  rw [← Real.rpow_mul_natCast hx, div_mul_cancel₀ _ (by exact_mod_cast hn), Real.rpow_natCast]

lemma above {x y : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : n ≠ 0) (h : x^m < y^n) :
    x ^ ((m : ℝ) / n) < y := by
  by_contra! h'
  exact (not_le.mpr h) (ratPow hx hn ▸ pow_le_pow_left₀ hy h' n : y^n ≤ x^m)

lemma below {x y : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0) (h : y^n < x^m) :
    y < x ^ ((m : ℝ) / n) := by
  by_contra! h'
  have h'' := pow_le_pow_left₀ (Real.rpow_nonneg hx _) h' n
  rw [ratPow hx hn] at h''
  exact (not_le.mpr h) h''

lemma sign75 : F (3/4) < 0 := by
  unfold F U W
  linarith only [
    above (x:=2) (y:=1.682) (m:=3) (n:=4) (by norm_num) (by norm_num) (by decide) (by norm_num),
    above (x:=2/3) (y:=0.738) (m:=3) (n:=4) (by norm_num) (by norm_num) (by decide) (by norm_num),
    above (x:=1/3) (y:=0.439) (m:=3) (n:=4) (by norm_num) (by norm_num) (by decide) (by norm_num),
    above (x:=1/4) (y:=0.354) (m:=3) (n:=4) (by norm_num) (by norm_num) (by decide) (by norm_num)]

lemma sign80 : 0 < F (4/5) ∧ B (4/5) < 0 ∧ C (4/5) < 0 := by
  unfold F B C U W V
  refine ⟨?_, ?_, ?_⟩
  · linarith only [
      below (x:=2) (y:=1.741) (m:=4) (n:=5) (by norm_num) (by decide) (by norm_num),
      below (x:=2/3) (y:=0.722) (m:=4) (n:=5) (by norm_num) (by decide) (by norm_num),
      below (x:=1/3) (y:=0.415) (m:=4) (n:=5) (by norm_num) (by decide) (by norm_num),
      below (x:=1/4) (y:=0.329) (m:=4) (n:=5) (by norm_num) (by decide) (by norm_num)]
  · linarith only [
      above (x:=2) (y:=1.742) (m:=4) (n:=5) (by norm_num) (by norm_num) (by decide) (by norm_num),
      above (x:=1/2) (y:=0.575) (m:=4) (n:=5) (by norm_num) (by norm_num) (by decide) (by norm_num),
      above (x:=1/4) (y:=0.330) (m:=4) (n:=5) (by norm_num) (by norm_num) (by decide) (by norm_num)]
  · linarith only [
      above (x:=2) (y:=1.742) (m:=4) (n:=5) (by norm_num) (by norm_num) (by decide) (by norm_num),
      above (x:=2/3) (y:=0.723) (m:=4) (n:=5) (by norm_num) (by norm_num) (by decide) (by norm_num),
      above (x:=4/9) (y:=0.523) (m:=4) (n:=5) (by norm_num) (by norm_num) (by decide) (by norm_num)]

lemma BC_neg {s : ℝ} (hs : 0 < s) (hst : s < 4 / 5) : B s < 0 ∧ C s < 0 := by
  obtain ⟨_,hb,hc⟩ := sign80
  have hb' := mul_neg_of_pos_of_neg hs hb
  have hc' := mul_neg_of_pos_of_neg hs hc
  simp only [B,C,U,V,W] at hb' hc' ⊢
  constructor
  · linarith only [hb', slope (x:=2) hs hst (by norm_num) (by norm_num),
      slope (x:=1/2) hs hst (by norm_num) (by norm_num),
      slope (x:=1/4) hs hst (by norm_num) (by norm_num)]
  · linarith only [hc', slope (x:=2) hs hst (by norm_num) (by norm_num),
      slope (x:=2/3) hs hst (by norm_num) (by norm_num),
      slope (x:=4/9) hs hst (by norm_num) (by norm_num)]

structure Root (r : ℝ) : Prop where
  lo : 3/4 < r
  hi : r < 4/5
  zero : F r = 0

lemma root_exists : ∃ r, Root r := by
  have cf : Continuous F := by
    unfold F U W
    repeat' first | apply Continuous.sub | apply Continuous.add | apply Continuous.const_mul |
      exact continuous_const | exact Real.continuous_const_rpow (by norm_num)
  obtain ⟨r, ⟨h1,h2⟩, h3⟩ := intermediate_value_Ioo (show (3:ℝ)/4 ≤ 4/5 by norm_num)
    cf.continuousOn (show (0:ℝ) ∈ Ioo (F (3/4)) (F (4/5)) from ⟨sign75, sign80.1⟩)
  exact ⟨r, h1,h2,h3⟩

variable {r t : ℝ}

lemma Root.pos (hr : Root r) : 0 < r := lt_trans (by norm_num) hr.lo

lemma Root.left (hr : Root r) (ht : 0 < t) (hlt : t < r) : F t < 0 := by
  have h := F_slope ht hlt
  rw [hr.zero, mul_zero] at h
  exact neg_of_mul_neg_right h hr.pos.le

lemma Root.right (hr : Root r) (hlt : r < t) : 0 < F t := by
  have h := F_slope hr.pos hlt
  rw [hr.zero, mul_zero] at h
  exact pos_of_mul_pos_right h hr.pos.le

lemma Root.unique (hr : Root r) (ht : 0 < t) (hz : F t = 0) : t = r := by
  rcases lt_trichotomy t r with h|h|h
  · exact ((hr.left ht h).ne hz).elim
  · exact h
  · exact ((hr.right h).ne' hz).elim

lemma Root.different (hr : Root r) : 0 < A r := by
  linarith [(BC_neg hr.pos hr.hi).1, F_eq r, hr.zero]

end Randic
