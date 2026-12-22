import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace Nimfa

def endemic (r : ℝ) := (r - 1) / r
def rhs (r u v : ℝ) := -u + (1 - u) * r * v

/-- Entries of B = W, since S = I. -/
def B (r : ℝ) (i j : Bool) : ℝ := if i = j then 0 else r

/-- Symmetric nonnegative two-node matrix with both links present. -/
def Linked (r : ℝ) : Prop :=
  ∀ i j, 0 ≤ B r i j ∧ B r i j = B r j i ∧ (i ≠ j → 0 < B r i j)

/-- Spectral radius via roots of the two by two determinant. -/
def detShift (r : ℝ) (z : ℂ) :=
  (z - B r false false) * (z - B r true true) -
    (B r false true : ℂ) * B r true false

def Radius (r ρ : ℝ) : Prop :=
  detShift r ρ = 0 ∧ ∀ z : ℂ, detShift r z = 0 → ‖z‖ ≤ ρ

theorem network {r : ℝ} (hr : 0 < r) : Linked r ∧ Radius r r := by
  constructor
  · intro i j
    cases i <;> cases j <;> simp [B, hr, hr.le]
  · have factor (z : ℂ) : detShift r z = (z - r) * (z + r) := by
      simp [detShift, B]
      ring
    refine ⟨by simp [factor], ?_⟩
    intro z hz
    rw [factor, mul_eq_zero] at hz
    rcases hz with h | h
    · rw [sub_eq_zero.mp h, Complex.norm_of_nonneg hr.le]
    · rw [eq_neg_of_add_eq_zero_left h, norm_neg, Complex.norm_of_nonneg hr.le]

theorem eq_pos {r : ℝ} (hr : 1 < r) : 0 < endemic r :=
  div_pos (sub_pos.mpr hr) (by linarith)

/-- Both cure rates are identically one. The two entries of the positive
    equilibrium coincide, so the same equation checks each. -/
def Admissible (r u v : ℝ) : Prop :=
  0 < (1 : ℝ) ∧ 1 < r ∧ Linked r ∧ Radius r r ∧
  0 < endemic r ∧ endemic r < 1 ∧ rhs r (endemic r) (endemic r) = 0 ∧
  u ∈ Icc 0 (endemic r) ∧ v ∈ Icc 0 (endemic r) ∧ (0 < u ∨ 0 < v)

theorem admissible {r : ℝ} (hr : 1 < r) : Admissible r (endemic r) 0 := by
  have h : 0 < r := by linarith
  have ha := eq_pos hr
  exact ⟨one_pos, hr, (network h).1, (network h).2, ha,
    (div_lt_iff₀ h).mpr (by linarith),
    by unfold rhs endemic; field_simp; ring,
    ⟨ha.le, le_rfl⟩, ⟨le_rfl, ha.le⟩, Or.inl ha⟩

def rate (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

theorem above (n : ℕ) : 1 < rate n := by
  unfold rate
  exact lt_add_of_pos_right _ (by positivity)

theorem threshold : Tendsto rate atTop (𝓝 1) := by
  unfold rate
  simpa! only [add_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1

theorem hypotheses :
    (∀ n, Admissible (rate n) (endemic (rate n)) 0) ∧
    (∀ i j, Tendsto (fun n => B (rate n) i j) atTop (𝓝 (B 1 i j))) ∧
    Linked 1 ∧ Radius 1 1 := by
  refine ⟨fun n => admissible (above n), ?_, network one_pos⟩
  intro i j
  by_cases h : i = j
  · simp [B, h]
  · simpa [B, h] using threshold

structure Solution (r : ℝ) (x y : ℝ → ℝ) : Prop where
  startX : x 0 = endemic r
  startY : y 0 = 0
  dx : ∀ t ∈ Ici 0, HasDerivWithinAt x (rhs r (x t) (y t)) (Ici 0) t
  dy : ∀ t ∈ Ici 0, HasDerivWithinAt y (rhs r (y t) (x t)) (Ici 0) t

variable {r : ℝ} {x y : ℝ → ℝ}

theorem cancellation (r u v : ℝ) :
    rhs r u v - rhs r v u = -(1 + r) * (u - v) := by
  unfold rhs
  ring

theorem difference (s : Solution r x y) (t : ℝ) (ht : 0 ≤ t) :
    x t - y t = endemic r * exp (-(1 + r) * t) := by
  let f := fun u => (x u - y u) * exp ((1 + r) * u)
  have diff (u : ℝ) (hu : u ∈ Ici 0) : HasDerivWithinAt f 0 (Ici 0) u := by
    have d := (s.dx u hu).sub (s.dy u hu)
    rw [cancellation] at d
    have e := ((hasDerivAt_id' u).const_mul (1 + r)).exp
    convert d.fun_mul e.hasDerivWithinAt using 1 <;> first | rfl | (simp only [Pi.sub_apply]; ring)
  have cont : ContinuousOn f (Icc 0 t) :=
    fun u hu => (diff u hu.1).continuousWithinAt.mono Icc_subset_Ici_self
  have h := constant_of_has_deriv_right_zero cont
    (fun u hu => (diff u hu.1).mono (Ici_subset_Ici.mpr hu.1)) t ⟨ht, le_rfl⟩
  simp only [f, s.startX, s.startY, sub_zero, mul_zero, exp_zero, mul_one] at h
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos _).ne']
  exact h

def norm2 (u v : ℝ) := √(u^2 + v^2)
def error (r : ℝ) (x y b : ℝ → ℝ) (t : ℝ) :=
  norm2 (x t - b t) (y t - b t) / norm2 (endemic r) (endemic r)

theorem projection (hr : 1 < r) (s : Solution r x y) (b : ℝ → ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    exp (-(1 + r) * t) / 2 ≤ error r x y b t := by
  have ha := eq_pos hr
  unfold error norm2
  rw [← sqrt_div (by positivity), ← sqrt_sq (show 0 ≤ exp (-(1 + r) * t) / 2 by positivity)]
  apply sqrt_le_sqrt
  rw [le_div_iff₀ (by positivity)]
  have h := congrArg (fun z : ℝ => z^2) (difference s t ht)
  nlinarith only [h, sq_nonneg (x t + y t - 2*b t)]

theorem integrated (hr : 1 < r) (s : Solution r x y) (b : ℝ → ℝ)
    (hi : IntegrableOn (error r x y b) (Ioi 0)) :
    1 / (2 * (1 + r)) ≤ ∫ t in Ioi 0, error r x y b t := by
  have hn : -(1 + r) < 0 := by linarith
  have h : IntegrableOn (fun t => exp (-(1 + r) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi hn 0
  have l := setIntegral_mono_on (Integrable.div_const h 2) hi measurableSet_Ioi
    (fun t ht => projection hr s b t (le_of_lt ht))
  rw [integral_div, integral_exp_mul_Ioi hn, mul_zero, exp_zero] at l
  rw [neg_div_neg_eq, div_div, mul_comm (1 + r)] at l
  exact l

/-- Common coordinate of (20), after evaluating (19) and w. -/
def apx (r t : ℝ) := (1 + tanh ((r - 1) / 2 * t)) / 2 * endemic r

theorem floor_limit :
    Tendsto (fun n => 1 / (2 * (1 + rate n))) atTop (𝓝 (1 / 4 : ℝ)) := by
  have d := (threshold.const_add 1).const_mul 2
  have c : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  convert c.div d (by norm_num) using 2
  all_goals norm_num

theorem no_convergence (X Y : ℕ → ℝ → ℝ)
    (s : ∀ n, Solution (rate n) (X n) (Y n))
    (hi : ∀ n, IntegrableOn (error (rate n) (X n) (Y n) (apx (rate n))) (Ioi 0)) :
    ¬ Tendsto (fun n => ∫ t in Ioi 0, error (rate n) (X n) (Y n) (apx (rate n)) t)
      atTop (𝓝 0) := by
  intro h
  have bad := le_of_tendsto_of_tendsto floor_limit h
    (Eventually.of_forall fun n => integrated (above n) (s n) _ (hi n))
  norm_num at bad


open scoped NNReal

/-- Solve a bounded globally Lipschitz scalar equation on the positive half-line
    by taking consistent restrictions on compact intervals. -/
theorem global_scalar (F : ℝ → ℝ → ℝ) (u : ℝ) (K L : ℝ≥0)
    (lip : ∀ t, LipschitzWith K (F t))
    (ct : ∀ z, Continuous (fun t => F t z))
    (bd : ∀ t ≥ 0, ∀ z, ‖F t z‖ ≤ L) :
    ∃ m : ℝ → ℝ, m 0 = u ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt m (F t (m t)) (Ici 0) t := by
  have localSol (T : ℝ) (hT : 0 ≤ T) :
      ∃ m : ℝ → ℝ, m 0 = u ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt m (F t (m t)) (Icc 0 T) t := by
    let a : ℝ≥0 := ⟨L*T, by positivity⟩
    have h : IsPicardLindelof F (⟨0, le_rfl, hT⟩ : Icc 0 T) u a 0 L K := by
      refine ⟨fun t _ => (lip t).lipschitzOnWith,
        fun z _ => (ct z).continuousOn, fun t ht z _ => bd t ht.1 z, ?_⟩
      simp [a, max_eq_left hT]
      exact le_rfl
    exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose g hg dg using localSol
  have agree (T U v : ℝ) (hT : 0 ≤ T) (hU : 0 ≤ U) (hv : 0 ≤ v)
      (hvt : v ≤ T) (hvu : v ≤ U) : g T hT v = g U hU v := by
    have D (w : ℝ) (hw : 0 ≤ w) (hwv : v ≤ w) (t : ℝ) (ht : t ∈ Icc 0 v) :=
      dg w hw t ⟨ht.1, ht.2.trans hwv⟩
    refine ODE_solution_unique (f := g T hT) (g := g U hU) (a := 0) (b := v)
      lip (fun t ht => (D T hT hvt t ht).continuousWithinAt.mono
        (Icc_subset_Icc_right hvt)) ?_
      (fun t ht => (D U hU hvu t ht).continuousWithinAt.mono
        (Icc_subset_Icc_right hvu)) ?_ ((hg T hT).trans (hg U hU).symm) ⟨hv, le_rfl⟩
    · exact fun t ht => (D T hT hvt t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2.trans_le hvt⟩)
    · exact fun t ht => (D U hU hvu t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2.trans_le hvu⟩)
  let m := fun t => g (|t|+1) (by positivity) t
  refine ⟨m, hg _ _, fun t ht => ?_⟩
  let T := |t| + 1
  have hT : 0 ≤ T := by unfold T; positivity
  have htT : t < T := lt_of_le_of_lt (le_abs_self t) (lt_add_one _)
  have same (v : ℝ) (hv : v ∈ Icc 0 T) : m v = g T hT v :=
    agree _ _ _ _ hT hv.1 ((le_abs_self _).trans (lt_add_one _).le) hv.2
  have near : Icc 0 T ∈ 𝓝[Ici 0] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htT))
  have he := same t ⟨ht, htT.le⟩
  rw [he]
  exact ((dg T hT t ⟨ht, htT.le⟩).mono_of_mem_nhdsWithin near).congr_of_eventuallyEq
    (eventually_of_mem near same) he

def clip (z : ℝ) := min (max z (1/2)) 2
def d (r t : ℝ) := exp (-(1+r)*t) / 2
def field (r t z : ℝ) := (r-1) * (clip z * (1-clip z) + d r t ^ 2)

theorem clip_range (z : ℝ) : 1/2 ≤ clip z ∧ clip z ≤ 2 :=
  ⟨le_min (le_max_right ..) (by norm_num), min_le_right ..⟩

theorem d_range (hr : 1 < r) {t : ℝ} (ht : 0 ≤ t) :
    0 < d r t ∧ d r t ≤ 1/2 := by
  unfold d
  exact ⟨by positivity, div_le_div_of_nonneg_right
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)) (by norm_num)⟩

theorem clipped_exists (hr : 1 < r) :
    ∃ m : ℝ → ℝ, m 0 = 1/2 ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt m (field r t (m t)) (Ici 0) t := by
  have hp : 0 < r-1 := by linarith
  refine global_scalar (field r) (1/2) ⟨(r-1)*4, by positivity⟩
    ⟨(r-1)*4, by positivity⟩ ?_ ?_ ?_
  · intro t
    have hc : LipschitzWith 1 clip := (LipschitzWith.id.max_const (1/2)).min_const 2
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have h := hc.dist_le_mul u v
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    rw [Real.dist_eq, Real.dist_eq, show field r t u - field r t v =
      (r-1)*(1-clip u-clip v)*(clip u-clip v) by unfold field; ring, abs_mul, abs_mul,
      abs_of_pos hp]
    have h1 := clip_range u
    have h2 := clip_range v
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      hp.le) h (abs_nonneg _) (by change 0 ≤ (r-1)*4; positivity)
  · intro z
    unfold field d
    fun_prop
  · intro t ht z
    obtain ⟨hl, hu⟩ := clip_range z
    obtain ⟨hd, he⟩ := d_range hr ht
    rw [Real.norm_eq_abs, field, abs_mul, abs_of_pos hp]
    change _ ≤ (r-1)*4
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (clip z - 1/2), sq_nonneg (d r t)]

theorem d_deriv (r t : ℝ) : HasDerivAt (d r) (-(1+r) * d r t) t := by
  convert (((hasDerivAt_id' t).const_mul (-(1+r))).exp.div_const 2) using 1 <;>
    first | rfl | (unfold d; ring)

variable {m : ℝ → ℝ}
structure Mean (r : ℝ) (m : ℝ → ℝ) : Prop where
  start : m 0 = 1/2
  dm : ∀ t ∈ Ici 0, HasDerivWithinAt m ((r-1)*(m t*(1-m t)+d r t^2)) (Ici 0) t
  bounds : ∀ t ≥ 0, 1/2 ≤ m t ∧ m t ≤ 1-d r t

theorem mean_exists (hr : 1 < r) : ∃ m : ℝ → ℝ, Mean r m := by
  obtain ⟨m,h0,dm⟩ := clipped_exists hr
  have bounds (t : ℝ) (ht : 0 ≤ t) : 1/2 ≤ m t ∧ m t ≤ 1-d r t := by
    have ct : ContinuousOn m (Icc 0 t) :=
      fun u hu => (dm u hu.1).continuousWithinAt.mono Icc_subset_Ici_self
    have dr (u : ℝ) (hu : u ∈ Ico 0 t) :=
      (dm u hu.1).mono (Ici_subset_Ici.mpr hu.1)
    constructor
    · apply neg_le_neg_iff.mp
      refine image_le_of_deriv_right_lt_deriv_boundary (f := fun z => -m z)
        (f' := fun z => -field r z (m z)) ct.neg (fun u hu => (dr u hu).neg)
        (B := fun _ => -(1/2)) (B' := fun _ => 0) (by simp [h0])
        (fun u => hasDerivAt_const u _) ?_ (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
      intro u _ hu
      change -m u = -(1/2) at hu
      rw [neg_inj] at hu
      simp only [hu, field, neg_lt_zero]
      have hc : clip (1/2) = 1/2 := by norm_num [clip]
      rw [hc]
      exact mul_pos (by linarith) (by nlinarith [sq_nonneg (d r u)])
    · refine image_le_of_deriv_right_lt_deriv_boundary ct dr
        (B := fun u => 1-d r u) (B' := fun u => -(-(1+r)*d r u))
        (by norm_num [h0, d]) (fun u => (d_deriv r u).const_sub 1) ?_
        (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
      intro u hu he
      obtain ⟨hp, hb⟩ := d_range hr hu.1
      have hc : clip (m u) = 1 - d r u := by
        rw [clip, he, max_eq_left (by linarith), min_eq_left (by linarith)]
      unfold field
      rw [hc]
      nlinarith only [hp]
  refine ⟨m,h0,?_,bounds⟩
  intro t ht
  have b := bounds t ht
  have hp := (d_range hr ht).1
  have hc : clip (m t) = m t := by
    rw [clip, max_eq_left b.1, min_eq_left (by linarith [b.2])]
  simpa only [field, hc] using dm t ht
end Nimfa
