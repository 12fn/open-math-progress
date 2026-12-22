import Mathlib.Analysis.SpecialFunctions.Artanh
import Nimfa

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace Nimfa

variable {r : ℝ} {m : ℝ → ℝ}

def slow (r t : ℝ) := exp (-((r-1)/2)*t)

theorem mean_lower (hr : 1 < r) (hm : Mean r m) (t : ℝ) (ht : 0 ≤ t) :
    1 - slow r t ≤ m t := by
  have ct : ContinuousOn m (Icc 0 t) :=
    fun u hu => (hm.dm u hu.1).continuousWithinAt.mono Icc_subset_Ici_self
  have de (u : ℝ) : HasDerivAt (slow r) (slow r u * (-((r-1)/2))) u := by
    unfold slow
    simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (-((r-1)/2))).exp
  apply neg_le_neg_iff.mp
  refine image_le_of_deriv_right_lt_deriv_boundary (f := fun z => -m z)
    (f' := fun z => -((r-1)*(m z*(1-m z)+d r z^2))) ct.neg
    (fun u hu => ((hm.dm u hu.1).mono (Ici_subset_Ici.mpr hu.1)).neg)
    (B := fun u => -(1-slow r u)) (B' := fun u => -(-(slow r u * (-((r-1)/2)))))
    (by norm_num [hm.start, slow]) (fun u => ((de u).const_sub 1).neg) ?_
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  intro u hu he
  change -m u = -(1 - slow r u) at he
  rw [neg_inj] at he
  have h1 : 1 - m u = slow r u := by linarith
  have pp : 0 < slow r u := exp_pos _
  have h2 := mul_le_mul_of_nonneg_right (hm.bounds u hu.1).1 pp.le
  have h3 := sq_pos_of_pos (d_range hr hu.1).1
  rw [h1]
  nlinarith only [mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt h2 h3) (sub_pos.mpr hr)]

def left (r : ℝ) (m : ℝ → ℝ) (t : ℝ) := endemic r * (m t + d r t)
def right (r : ℝ) (m : ℝ → ℝ) (t : ℝ) := endemic r * (m t - d r t)

theorem solve (hr : 1 < r) (hm : Mean r m) : Solution r (left r m) (right r m) := by
  have h : 0 < r := by linarith
  constructor
  · norm_num [left, hm.start, d]
  · norm_num [right, hm.start, d]
  · intro t ht
    convert ((hm.dm t ht).add (d_deriv r t).hasDerivWithinAt).const_mul (endemic r)
      using 1 <;> first | rfl | (unfold rhs left right endemic; field_simp; ring)
  · intro t ht
    convert ((hm.dm t ht).sub (d_deriv r t).hasDerivWithinAt).const_mul (endemic r)
      using 1 <;> first | rfl | (unfold rhs left right endemic; field_simp; ring)

theorem apx_eq (r t : ℝ) :
    apx r t = (1 / (1 + slow r t ^ 2)) * endemic r := by
  unfold apx slow
  rw [tanh_eq, neg_mul, exp_neg]
  have h := exp_pos ((r-1)/2*t)
  congr 1
  field_simp
  ring

theorem slow_range (hr : 1 < r) {t : ℝ} (ht : 0 ≤ t) :
    0 < slow r t ∧ slow r t ≤ 1 ∧ d r t ≤ slow r t := by
  unfold d slow
  refine ⟨exp_pos _, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith) ht), ?_⟩
  have h : exp (-(1+r)*t) ≤ exp (-((r-1)/2)*t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)
  linarith [exp_pos (-(1+r)*t)]

theorem physical (hr : 1 < r) (hm : Mean r m) (t : ℝ) (ht : 0 ≤ t) :
    left r m t ∈ Icc 0 (endemic r) ∧ right r m t ∈ Icc 0 (endemic r) := by
  obtain ⟨h1,h2⟩ := hm.bounds t ht
  obtain ⟨h3,h4⟩ := d_range hr ht
  have mul (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) : endemic r * z ∈ Icc 0 (endemic r) :=
    ⟨mul_nonneg (eq_pos hr).le hz, mul_le_of_le_one_right (eq_pos hr).le hu⟩
  exact ⟨mul _ (by linarith) (by linarith), mul _ (by linarith) (by linarith)⟩

theorem envelope (hr : 1 < r) (hm : Mean r m) (t : ℝ) (ht : 0 ≤ t) :
    ‖error r (left r m) (right r m) (apx r) t‖ ≤ 2 * slow r t := by
  obtain ⟨h1,h2⟩ := hm.bounds t ht
  obtain ⟨h3,h4⟩ := d_range hr ht
  obtain ⟨h5,h6,h7⟩ := slow_range hr ht
  have h8 := mean_lower hr hm t ht
  have ha := eq_pos hr
  have q1 : 1 / (1 + slow r t ^ 2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have q2 : 1 - slow r t ≤ 1 / (1 + slow r t ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg h5.le 3]
  have bound (z : ℝ) (hz : 1 - 2 * slow r t ≤ z) (hu : z ≤ 1) :
      (endemic r * z - apx r t)^2 ≤ (2*slow r t)^2 * endemic r ^ 2 := by
    rw [apx_eq, mul_comm _ (endemic r), ← mul_sub, mul_pow, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact sq_le_sq' (by linarith) (by linarith)
  unfold error norm2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sqrt_div (by positivity),
    ← sqrt_sq (show 0 ≤ 2 * slow r t by positivity)]
  apply sqrt_le_sqrt
  rw [div_le_iff₀ (by positivity), mul_add]
  exact add_le_add (bound (m t + d r t) (by linarith) (by linarith))
    (bound (m t - d r t) (by linarith) (by linarith))

theorem finite (hr : 1 < r) (hm : Mean r m) :
    IntegrableOn (error r (left r m) (right r m) (apx r)) (Ioi 0) := by
  have h : IntegrableOn (slow r) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith : -((r-1)/2) < 0) 0
  have cm : ContinuousOn m (Ioi 0) :=
    fun t ht => (hm.dm t (Ioi_subset_Ici_self ht)).continuousWithinAt.mono Ioi_subset_Ici_self
  have ca : Continuous (apx r) := by
    simp_rw [show apx r = fun t => 1 / (1 + slow r t ^ 2) * endemic r from funext (apx_eq r)]
    unfold slow
    fun_prop (disch := intro x; positivity)
  have ce : ContinuousOn (error r (left r m) (right r m) (apx r)) (Ioi 0) := by
    unfold error norm2 left right d
    fun_prop
  exact (Integrable.const_mul h 2).mono' (ce.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => envelope hr hm t (le_of_lt ht))

theorem counterexample :
    ∃ X Y : ℕ → ℝ → ℝ, (∀ n, Solution (rate n) (X n) (Y n)) ∧
    (∀ n t, 0 ≤ t → X n t ∈ Icc 0 (endemic (rate n)) ∧ Y n t ∈ Icc 0 (endemic (rate n))) ∧
    (∀ n, IntegrableOn (error (rate n) (X n) (Y n) (apx (rate n))) (Ioi 0)) ∧
    ¬ Tendsto (fun n => ∫ t in Ioi 0, error (rate n) (X n) (Y n) (apx (rate n)) t)
      atTop (𝓝 0) := by
  choose M hM using fun n => mean_exists (above n)
  have hs := fun n => solve (above n) (hM n)
  have hi := fun n => finite (above n) (hM n)
  exact ⟨_, _, hs, fun n => physical (above n) (hM n), hi, no_convergence _ _ hs hi⟩

theorem unique_endemic (hr : 1 < r) {u v : ℝ} (hu : 0 < u)
    (h1 : rhs r u v = 0) (h2 : rhs r v u = 0) :
    u = endemic r ∧ v = endemic r := by
  have h := cancellation r u v
  rw [h1, h2, sub_self, eq_comm, mul_eq_zero] at h
  have huv := sub_eq_zero.mp (h.resolve_left (by linarith))
  subst v
  have hz : u * (u*r - (r-1)) = 0 := by unfold rhs at h1; linarith
  have he : u = endemic r := (eq_div_iff (by linarith : r ≠ 0)).mpr
    (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu.ne'))
  exact ⟨he,he⟩

/-- Equation (20) for unit cures, with (19) and the prior definition of w.
    The two principal eigenvector entries are both 1 / √2. -/
def eq20 (r u v t : ℝ) :=
  let a := endemic r
  let w := (r-1) * (1 * (1 / √2)^2 + 1 * (1 / √2)^2)
  let phase := artanh (2 * ((a*u + a*v) / norm2 a a ^ 2) - 1)
  (1/2) * (1 + tanh (w/2 * t + phase)) * a

theorem specialize (hr : 1 < r) : eq20 r (endemic r) 0 = apx r := by
  funext t
  have ha := eq_pos hr
  have h : 2 * ((endemic r * endemic r + endemic r * 0) /
      norm2 (endemic r) (endemic r) ^ 2) - 1 = 0 := by
    unfold norm2
    rw [sq_sqrt (by positivity)]
    field_simp
    ring
  have hw : (1 : ℝ) * (1 / √2)^2 + 1 * (1 / √2)^2 = 1 := by
    rw [div_pow, sq_sqrt (by norm_num)]
    norm_num
  unfold eq20 apx
  dsimp only
  rw [h, artanh_zero, hw, mul_one, add_zero]
  ring

def raw (r : ℝ) (x y : ℝ → ℝ) (t : ℝ) :=
  let b := eq20 r (x 0) (y 0) t
  norm2 (x t - b) (y t - b)

def statistic (r : ℝ) (x y : ℝ → ℝ) :=
  1 / norm2 (endemic r) (endemic r) * ∫ t in Ioi 0, raw r x y t

theorem translate (hr : 1 < r) (s : Solution r x y) :
    statistic r x y = ∫ t in Ioi 0, error r x y (apx r) t := by
  unfold statistic raw error
  rw [s.startX, s.startY, specialize hr, integral_div, one_div, div_eq_inv_mul]

/-- Existential witness with normalization outside the integral. -/
theorem refutation :
    ∃ X Y : ℕ → ℝ → ℝ,
      (∀ n, Admissible (rate n) (X n 0) (Y n 0)) ∧
      (∀ n, Solution (rate n) (X n) (Y n)) ∧
      (∀ n t, 0 ≤ t → X n t ∈ Icc 0 (endemic (rate n)) ∧
        Y n t ∈ Icc 0 (endemic (rate n))) ∧
      (∀ n, IntegrableOn (raw (rate n) (X n) (Y n)) (Ioi 0)) ∧
      (∀ n, 1 / (2 * (1 + rate n)) ≤ statistic (rate n) (X n) (Y n)) ∧
      ¬ Tendsto (fun n => statistic (rate n) (X n) (Y n)) atTop (𝓝 0) := by
  obtain ⟨X,Y,hs,hb,hi,hne⟩ := counterexample
  refine ⟨X,Y,?_,hs,hb,?_,?_,?_⟩
  · intro n
    rw [(hs n).startX, (hs n).startY]
    exact hypotheses.1 n
  · intro n
    let a := endemic (rate n)
    have ha : 0 < a := eq_pos (above n)
    have hn : norm2 a a ≠ 0 := by unfold norm2; positivity
    have h := Integrable.const_mul (hi n) (norm2 a a)
    have he : raw (rate n) (X n) (Y n) = fun t =>
        norm2 a a * error (rate n) (X n) (Y n) (apx (rate n)) t := by
      funext t
      unfold raw error
      rw [(hs n).startX, (hs n).startY, specialize (above n), mul_div_cancel₀ _ hn]
    rw [he]
    exact h
  · intro n
    rw [translate (above n) (hs n)]
    exact integrated (above n) (hs n) _ (hi n)
  · simp_rw [fun n => translate (above n) (hs n)]
    exact hne

#print axioms hypotheses
#print axioms difference
#print axioms projection
#print axioms integrated
#print axioms no_convergence
#print axioms counterexample
#print axioms unique_endemic
#print axioms specialize
#print axioms refutation
end Nimfa
