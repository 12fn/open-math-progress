import Result
noncomputable section
namespace Sing
open MeasureTheory Set Real
open scoped ENNReal
open ENNReal (ofReal)

lemma scaleAll (g : ℝ → ℝ≥0∞) {d : ℝ} (hd : d ≠ 0) :
    (∫⁻ x, g x) = ∫⁻ t, ofReal |d| * g (d*t) := by
  have him : (fun t => d*t) '' (univ : Set ℝ) = univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => ⟨x/d,trivial,by field_simp⟩⟩
  have hch := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun t => d*t)
    (f' := fun _ => d) MeasurableSet.univ
    (fun t _ => (by simpa using ((hasDerivAt_id' t).const_mul d) :
      HasDerivAt (fun x => d*x) d t).hasDerivWithinAt)
    (fun _ _ _ _ h => mul_left_cancel₀ hd h) g
  rwa [him, setLIntegral_univ, setLIntegral_univ] at hch

abbrev unitI := Ioo (0:ℝ) 1

def triangle (G : ℝ → ℝ → ℝ≥0∞) :=
  ∫⁻ r in unitI, ∫⁻ p in Ioo 0 r, ofReal p * G p r

lemma radialLaw (G : ℝ → ℝ → ℝ≥0∞) (hG : Measurable (Function.uncurry G))
    {d k : ℝ} (hk : 0 < k) :
    (∫⁻ y in Ioi (0:ℝ), ofReal |d*y| * ∫⁻ r in Ioo (y*k) 1, G (y*k) r) =
      ofReal (|d| / k^2) * triangle G := by
  have e : (fun y : ℝ => k*y) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact mul_pos hk hy
    · intro hx
      exact ⟨x/k,div_pos hx hk,by field_simp⟩
  let g (p : ℝ) := ofReal p * ∫⁻ r in Ioo p 1, G p r
  have aux : (∫⁻ p in Ioi (0:ℝ), g p) = triangle G := by
    let f (p r : ℝ) := if p < r then ofReal p * G p r else 0
    have hm : Measurable (Function.uncurry f) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (measurable_fst.ennreal_ofReal.mul hG) measurable_const
    have a : (∫⁻ p in Ioi (0:ℝ), g p) = ∫⁻ p in Ioi (0:ℝ), ∫⁻ r in unitI, f p r := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro p hp
      dsimp only [g]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h : Ioi p ∩ unitI = Ioo p 1 := by
        ext r
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,lt_trans hp h.1,h.2⟩⟩
      rw [← h, ← setLIntegral_indicator measurableSet_Ioi]
      rfl
    rw [a, lintegral_lintegral_swap hm.aemeasurable]
    unfold triangle
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro r _
    dsimp only
    rw [← Ioi_inter_Iio, inter_comm, ← setLIntegral_indicator measurableSet_Iio]
    rfl
  have hch := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun t => k*t)
    (f' := fun _ => k) (measurableSet_Ioi (a := (0:ℝ)))
    (fun t _ => (by simpa using ((hasDerivAt_id' t).const_mul k) :
      HasDerivAt (fun x => k*x) k t).hasDerivWithinAt)
    (fun _ _ _ _ h => mul_left_cancel₀ hk.ne' h) g
  rw [e] at hch
  rw [← aux, hch, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only [g]
  rw [mul_comm y k, abs_mul, abs_of_pos hk, abs_of_pos (show 0 < y from hy),
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ |d| / k^2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ |d| / k^2 * k)]
  have : |d| / k^2 * k * (k*y) = |d| * y := by field_simp
  rw [this]

theorem disintegrate (F : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2))
    {d : ℝ} (hd : d ≠ 0) {s : Set ℝ} (hs : MeasurableSet s)
    {k : ℝ → ℝ} (hk : ∀ t ∈ s, 0 < k t)
    (hz : ∀ y ≤ 0, ∀ x r, F y x r = 0)
    (G : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hG : ∀ t, Measurable (Function.uncurry (G t)))
    (he : ∀ y > 0, ∀ t r, F y (d*y*t) r =
      s.indicator (fun u => (Ioo (y*k u) 1).indicator (G u (y*k u)) r) t) :
    (∫⁻ y, ∫⁻ x, ∫⁻ r, F y x r) =
      ∫⁻ t in s, ofReal (|d| / (k t)^2) * triangle (G t) := by
  have a : (∫⁻ y, ∫⁻ x, ∫⁻ r, F y x r) =
      ∫⁻ y in Ioi (0:ℝ), ∫⁻ t in s, ofReal |d*y| * ∫⁻ r, F y (d*y*t) r := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro y
    by_cases hy : 0 < y
    · rw [indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy),
        scaleAll _ (mul_ne_zero hd hy.ne'), ← lintegral_indicator hs]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ s
      · rw [indicator_of_mem ht]
      · simp [he y hy,ht]
    · rw [indicator_of_notMem (show y ∉ Ioi (0:ℝ) from hy)]
      simp [hz y (le_of_not_gt hy)]
  rw [a,lintegral_lintegral_swap]
  · apply setLIntegral_congr_fun hs
    intro t ht
    dsimp only
    rw [← radialLaw _ (hG t) (hk t ht)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    simp_rw [he y hy, indicator_of_mem ht, lintegral_indicator measurableSet_Ioo]
  · have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => F z.1.1 (d*z.1.1*z.1.2) z.2) :=
      hF.comp (show Measurable (fun z : (ℝ × ℝ) × ℝ => ((z.1.1,d*z.1.1*z.1.2),z.2)) by fun_prop)
    exact (Measurable.mul (by fun_prop : Measurable (fun z : ℝ × ℝ => ofReal |d*z.1|))
      hm.lintegral_prod_right').aemeasurable
