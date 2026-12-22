import Charts
noncomputable section
namespace Sing
open MeasureTheory Set Real
open scoped ENNReal
open ENNReal (ofReal)

lemma eSub (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ici (-3/8:ℝ), ofReal (|(-1:ℝ)| / (1/2+t)^2) * g (e t)) =
      ofReal (2/3) * ∫⁻ u in Ioc (0:ℝ) 12, g u := by
  have him : e '' Ici (-3/8) = Ioc 0 12 := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      change -3/8 ≤ t at ht
      have h : 0 < 1/2+t := by linarith
      exact ⟨div_pos (by norm_num) h, (div_le_iff₀ h).mpr (by linarith)⟩
    · rintro ⟨hu,hu'⟩
      refine ⟨3/2/u-1/2,?_,?_⟩
      · rw [mem_Ici]
        rw [le_sub_iff_add_le, le_div_iff₀ hu]
        linarith
      · unfold e
        rw [add_sub_cancel]
        field_simp
  have he (t : ℝ) (ht : t ∈ Ici (-3/8:ℝ)) :
      HasDerivAt e (-(3/2)/(1/2+t)^2) t := by
    have h : 0 < 1/2+t := by change -3/8 ≤ t at ht; linarith
    convert! (hasDerivAt_const t (3/2:ℝ)).div ((hasDerivAt_id' t).const_add (1/2)) h.ne' using 1
    ring
  have hi : InjOn e (Ici (-3/8)) := by
    intro a ha b hb h
    unfold e at h
    change -3/8 ≤ a at ha
    change -3/8 ≤ b at hb
    have h' := (div_eq_div_iff (by linarith : 1/2+a ≠ 0) (by linarith : 1/2+b ≠ 0)).mp h
    linarith
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
    (fun t ht => (he t ht).hasDerivWithinAt) hi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ici
  intro t _
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2/3),
    abs_div,abs_neg,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3/2), abs_one, abs_of_nonneg (sq_nonneg _)]
  ring_nf

lemma jSub (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in unitI, ofReal (|(8/3:ℝ)| / (2*L t)^2) * g (j t)) =
      ofReal (2/3) * ∫⁻ u in Ioo 12 D, g u := by
  have him : j '' unitI = Ioo 12 D := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      unfold j D
      constructor <;> linarith [Jmono ht.1,Jmono ht.2]
    · rintro ⟨hu,hu'⟩
      unfold D at hu'
      obtain ⟨t,⟨_,ht⟩,_⟩ := unique_inverse (12 + J 1 - u) ⟨by linarith, by linarith⟩
      refine ⟨t,⟨Jmono.lt_iff_lt.mp (by linarith),Jmono.lt_iff_lt.mp (by linarith)⟩,?_⟩
      unfold j
      linarith
  have hi : InjOn j unitI := fun a _ b _ h => Jmono.injective (by unfold j at h; linarith)
  have hd (t : ℝ) : HasDerivAt j (-(1/L t^2)) t := (Jderiv t).const_sub _
  rw [← him,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun t _ => (hd t).hasDerivWithinAt) hi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2/3),
    abs_neg,abs_of_nonneg (by positivity : 0 ≤ 1/L t^2), abs_of_pos (by norm_num : (0:ℝ)<8/3)]
  ring_nf

theorem directionLaw (f : Space → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in body Phys, f z) = ofReal (2/3) * ∫⁻ u in Ioo 0 D, T f u := by
  rw [partitionLaw f hf, endLaw f hf, vertexLaw f hf, eSub (T f), jSub (T f),
    ← mul_add, ← Ioc_union_Ioo_eq_Ioo (by norm_num : (0:ℝ) ≤ 12) Dgt,
    lintegral_union measurableSet_Ioo (disjoint_left.mpr (fun _ ha hb => not_lt.mpr ha.2 hb.1))]

def root (w : ℝ) := w ^ ((1:ℝ)/3)
lemma cubeSub (g : ℝ → ℝ≥0∞) :
    (∫⁻ w in unitI, g (root w)) = ∫⁻ r in unitI, ofReal (3*r^2) * g r := by
  have eq (r : ℝ) (h : 0 < r) : root (r^3) = r := by
    unfold root
    rw [← rpow_natCast_mul h.le]
    norm_num
  have hi : InjOn (fun r => r^3) unitI := fun a ha b hb h => by
    simpa only [eq a ha.1,eq b hb.1] using congrArg root h
  have him : (fun r => r^3) '' unitI = unitI := by
    ext x
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨pow_pos hr.1 _,pow_lt_one₀ hr.1.le hr.2 (by decide)⟩
    · intro hx
      refine ⟨root x, ⟨rpow_pos_of_pos hx.1 _,rpow_lt_one hx.1.le hx.2 (by norm_num)⟩,?_⟩
      unfold root
      dsimp only
      rw [← rpow_mul_natCast hx.1.le]
      norm_num
  have hd (r : ℝ) : HasDerivAt (fun t => t^3) (3*r^2) r := by
    convert! (hasDerivAt_id' r).pow 3 using 1
    norm_num
  have hc := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun r _ => (hd r).hasDerivWithinAt) hi (fun w => g (root w))
  rw [him] at hc
  rw [hc]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  simp only [eq r hr.1,abs_of_nonneg (by positivity : 0 ≤ 3*r^2)]

lemma sqSub (g : ℝ → ℝ≥0∞) (r : ℝ) (hr : 0 < r) :
    ofReal (3*r^2) * (∫⁻ h in unitI, g (r*√h)) =
      ofReal 6 * ∫⁻ p in Ioo 0 r, ofReal p * g p := by
  have eq (p : ℝ) (hp : 0 < p) : r * √((p/r)^2) = p := by
    rw [sqrt_sq (div_pos hp hr).le]
    field_simp
  have hi : InjOn (fun p => (p/r)^2) (Ioo 0 r) := fun a ha b hb h => by
    simpa only [eq a ha.1,eq b hb.1] using congrArg (fun x => r*√x) h
  have him : (fun p => (p/r)^2) '' Ioo 0 r = unitI := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨pow_pos (div_pos hp.1 hr) _,pow_lt_one₀ (div_pos hp.1 hr).le
        ((div_lt_one hr).mpr hp.2) (by decide)⟩
    · intro hx
      refine ⟨r*√x, ⟨mul_pos hr (sqrt_pos.mpr hx.1),mul_lt_of_lt_one_right hr
        (by nlinarith [sq_sqrt hx.1.le, hx.2])⟩,?_⟩
      dsimp only
      rw [mul_div_cancel_left₀ _ hr.ne',sq_sqrt hx.1.le]
  have hd (p : ℝ) : HasDerivAt (fun x => (x/r)^2) (2*p/r^2) p := by
    convert! ((hasDerivAt_id' p).div_const r).pow 2 using 1
    ring
  have hc := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun p _ => (hd p).hasDerivWithinAt) hi (fun h => g (r*√h))
  rw [him] at hc
  rw [hc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ofReal 6) _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro p hp
  have h := hp.1
  dsimp only
  rw [eq p h, abs_of_pos (by positivity : 0 < 2*p/r^2), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*r^2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
    show 3*r^2*(2*p/r^2) = 6*p by field_simp; ring]

def draw (u w h : ℝ) := dir (D*u) (root w * √h) (root w)

theorem uniform (f : Space → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in body Phys, f z) = ofReal (D/9) *
      ∫⁻ u in unitI, ∫⁻ w in unitI, ∫⁻ h in unitI, f (draw u w h) := by
  have hD : 0 < D := by linarith [Dgt]
  have him : (fun u => D*u) '' unitI = Ioo 0 D := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨mul_pos hD hu.1,mul_lt_of_lt_one_right hD hu.2⟩
    · intro hx
      exact ⟨x/D,⟨div_pos hx.1 hD,(div_lt_one hD).mpr hx.2⟩,by field_simp⟩
  have hd (t : ℝ) : HasDerivAt (fun x => D*x) D t := by simpa using (hasDerivAt_id' t).const_mul D
  have hc := lintegral_image_eq_lintegral_abs_deriv_mul (s := unitI) measurableSet_Ioo
    (fun u _ => (hd u).hasDerivWithinAt) (fun _ _ _ _ h => mul_left_cancel₀ hD.ne' h) (T f)
  rw [him] at hc
  rw [directionLaw f hf,hc,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ofReal (D/9)) _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro u _
  dsimp only [draw,T,triangle]
  rw [cubeSub (fun r => ∫⁻ h in unitI, f (dir (D*u) (r*√h) r)),
    ← mul_assoc, abs_of_pos hD, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2/3),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ofReal (D/9)) _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [sqSub (fun p => f (dir (D*u) p r)) r hr.1, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ D/9), show D/9*6 = 2/3*D by ring]

#print axioms Sing.volume_AG
#print axioms Sing.volume_phys
#print axioms Sing.ag_phys
#print axioms Sing.unique_inverse
#print axioms Sing.uniform

theorem completeness :
    (volume (body AG)).toReal / (volume (body Phys)).toReal =
    (Jtop - J 0)/D := by
  have h0 : J 0 ≤ Jtop := by
    have h := integral_nonneg (μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ)))
      (f := fun v => 1 / L v ^ 2) (fun _ => by positivity)
    rw [integral_ag] at h
    exact sub_nonneg.mp h
  have hD : 0 < D := by linarith [Dgt]
  rw [volume_AG, volume_phys, ENNReal.toReal_ofReal (by linarith),
    ← show D = 12 + J 1 - J 0 from rfl, ENNReal.toReal_ofReal (show 0 ≤ D / 9 by positivity)]
  field_simp

#print axioms Sing.physical_profile
#print axioms Sing.completeness
