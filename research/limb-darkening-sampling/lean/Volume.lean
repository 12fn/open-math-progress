import Core
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Sing
open Real Filter MeasureTheory Set
open scoped Topology ENNReal
open ENNReal (ofReal)

lemma radial (k : ℝ) (hk : 0 < k) :
    ∫⁻ y in Ioi (0:ℝ), ofReal y * ofReal (1-y*k) = ofReal (1 / (6*k^2)) := by
  let f (y : ℝ) := y*(1-y*k)
  have he : ∫ y in (0:ℝ)..(1/k), f y = 1 / (6*k^2) := by
    have hd (y : ℝ) : HasDerivAt (fun x : ℝ => x^2/2-k*x^3/3) (f y) y := by
      convert! (((hasDerivAt_id' y).pow 2).div_const 2).sub
        ((((hasDerivAt_id' y).pow 3).const_mul k).div_const 3) using 1
      unfold f
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
    field_simp
    ring
  rw [intervalIntegral.integral_of_le (by positivity)] at he
  rw [← he, ofReal_integral_eq_lintegral_ofReal]
  · rw [← Ioi_inter_Iic, inter_comm, ← setLIntegral_indicator measurableSet_Iic]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    have hp : 0 < y := hy
    by_cases h : y ≤ 1/k
    · rw [indicator_of_mem (show y ∈ Iic (1/k) from h)]
      exact (ENNReal.ofReal_mul hp.le).symm
    · rw [indicator_of_notMem (show y ∉ Iic (1/k) from h),
        ENNReal.ofReal_of_nonpos (sub_nonpos.mpr ((div_lt_iff₀ hk).mp (not_le.mp h)).le), mul_zero]
  · exact (show Continuous f by unfold f; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1/k))] with y hy
    exact mul_nonneg hy.1.le (sub_nonneg.mpr ((le_div_iff₀ hk).mp hy.2))

-- Angular substitution x = d*y*t, after taking the section in a.
theorem wedge (g : ℝ → ℝ → ℝ≥0∞) (d : ℝ) (hd : d ≠ 0) (s : Set ℝ)
    (hs : MeasurableSet s) (k : ℝ → ℝ) (hk : Measurable k)
    (hp : ∀ t ∈ s, 0 < k t)
    (hz : ∀ y ≤ 0, ∀ x, g y x = 0)
    (he : ∀ y > 0, ∀ t, g y (d*y*t) = s.indicator (fun u => ofReal (1-y*k u)) t) :
    (∫⁻ y, ∫⁻ x, g y x) = ∫⁻ t in s, ofReal (|d| / (6*k t^2)) := by
  have ha : (∫⁻ y, ∫⁻ x, g y x) =
      ∫⁻ y in Ioi (0:ℝ), ∫⁻ t in s, ofReal |d*y| * ofReal (1-y*k t) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro y
    by_cases hy : 0 < y
    · rw [indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy)]
      have hdy := mul_ne_zero hd hy.ne'
      have him : (fun t => d*y*t) '' (univ : Set ℝ) = univ := by
        ext x
        exact ⟨fun _ => trivial, fun _ => ⟨x/(d*y),trivial,by field_simp⟩⟩
      have hch := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun t => d*y*t)
        (f' := fun _ => d*y) MeasurableSet.univ
        (fun t _ => (by simpa using ((hasDerivAt_id' t).const_mul (d*y)) : HasDerivAt (fun x => d*y*x) (d*y) t).hasDerivWithinAt)
        (fun _ _ _ _ h => mul_left_cancel₀ hdy h) (g y)
      rw [him, setLIntegral_univ, setLIntegral_univ] at hch
      rw [hch, ← lintegral_indicator hs]
      apply lintegral_congr
      intro t
      rw [he y hy]
      by_cases ht : t ∈ s <;> simp [ht]
    · rw [indicator_of_notMem (show y ∉ Ioi (0:ℝ) from hy)]
      simp [hz y (le_of_not_gt hy)]
  rw [ha, lintegral_lintegral_swap]
  · apply setLIntegral_congr_fun hs
    intro t ht
    dsimp only
    have h := hp t ht
    have e : |d|/(6*k t^2) = |d| *(1/(6*k t^2)) := by ring
    rw [e, ENNReal.ofReal_mul (abs_nonneg _), ← radial _ h,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [abs_mul, abs_of_pos (show 0 < y from hy), ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
  · apply Measurable.aemeasurable
    unfold Function.uncurry
    fun_prop

def E (y x : ℝ) : ℝ≥0∞ :=
  if 0 < y ∧ 2*x ≤ 3*y/4 then ofReal (1-y/2+x) else 0

def V (s : Set ℝ) (x y : ℝ) : ℝ≥0∞ := by
  classical
  exact if 0 < x then s.indicator (fun t => ofReal (1-x*(2*L t))) (3*y/(8*x)) else 0

lemma Emeas : Measurable (Function.uncurry E) := by
  unfold Function.uncurry E
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le (f := fun a : ℝ × ℝ => 2*a.2) (g := fun a => 3*a.1/4) (by fun_prop) (by fun_prop))
  · fun_prop
  · fun_prop

lemma Vmeas (s : Set ℝ) (hs : MeasurableSet s) : Measurable (Function.uncurry (V s)) := by
  unfold Function.uncurry V
  apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) _ measurable_const
  let p (a : ℝ × ℝ) := 3*a.2/(8*a.1)
  have hm : Measurable p := by unfold p; fun_prop
  have h : Measurable (fun a : ℝ × ℝ => ofReal (1-a.1*(2*L (p a)))) := by unfold L; fun_prop
  convert! h.indicator (hm hs) using 1

lemma endVolume : (∫⁻ y, ∫⁻ x, E y x) = ofReal (4/3) := by
  rw [wedge E (-1) (by norm_num) (Ici (-3/8)) measurableSet_Ici (fun t => 1/2+t)
    (by fun_prop) (by intro t ht; change -3/8 ≤ t at ht; linarith)]
  · let f (t : ℝ) := |(-1:ℝ)| / (6 * (1/2+t)^2)
    let F (t : ℝ) := (-1/6) * (1/2+t)⁻¹
    have hd (t : ℝ) (ht : t ∈ Ici (-3/8 : ℝ)) : HasDerivAt F (f t) t := by
      change -3/8 ≤ t at ht
      have h : 0 < 1/2+t := by linarith
      convert! ((((hasDerivAt_id' t).const_add (1/2)).inv h.ne').const_mul (-1/6)) using 1
      unfold f
      norm_num
      field_simp
    have hl : Tendsto F atTop (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => 1/2+t) atTop atTop := by
        refine tendsto_atTop.2 fun x => ?_
        filter_upwards [eventually_ge_atTop x] with y hy using by linarith
      simpa only [F, Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp h).const_mul (-1/6 : ℝ)
    have hn : ∀ t ∈ Ioi (-3/8 : ℝ), 0 ≤ f t := by intros; unfold f; positivity
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hd hn hl)
          (ae_restrict_of_forall_mem measurableSet_Ioi hn),
        integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl]
    norm_num [F]
  · intro y hy x
    simp [E, not_lt.mpr hy]
  · intro y hy t
    have hh : 2*(-1*y*t) ≤ 3*y/4 ↔ -3/8 ≤ t := by
      have hm : y*(-3/8) ≤ y*t ↔ -3/8 ≤ t := mul_le_mul_iff_right₀ hy
      rw [← hm]
      constructor <;> intro h <;> linarith
    simp only [true_and, mem_Ici, E, hy, hh, indicator, show 1-y/2+-1*y*t = 1-y*(1/2+t) by ring]

lemma vertexVolume (s : Set ℝ) (hs : MeasurableSet s)
    (hi : IntegrableOn (fun v => 1 / L v ^ 2) s) :
    (∫⁻ x, ∫⁻ y, V s x y) = ofReal ((∫ v in s, 1 / L v ^ 2) / 9) := by
  rw [wedge (V s) (8/3) (by norm_num) s hs (fun t => 2*L t)
    (by unfold L; fun_prop) (by intro t _; exact mul_pos (by norm_num) (Lpos t))]
  · have e (t : ℝ) : |(8/3:ℝ)|/(6*(2*L t)^2) = 1/9*(1/L t^2) := by
      rw [abs_of_pos (by norm_num : (0:ℝ)<8/3)]
      have := Lpos t
      field_simp
      ring
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (1/9))
      (Filter.Eventually.of_forall (fun t => by change 0 ≤ (1:ℝ)/9*(1/L t^2); positivity)),
      integral_const_mul]
    congr 1
    ring
  · intro x hx y
    simp [V, not_lt.mpr hx]
  · intro x hx t
    unfold V
    rw [if_pos hx, show 3*(8/3*x*t)/(8*x) = t by field_simp]
