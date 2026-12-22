import Volume
noncomputable section
namespace Sing
open Real Filter MeasureTheory Set
open scoped Topology ENNReal
open ENNReal (ofReal)

-- Coefficients ((-c₃,c₄),c₂)
abbrev Space := (ℝ × ℝ) × ℝ
def body (P : ℝ → ℝ → ℝ → Prop) : Set Space :=
  {z | P z.2 (3*z.1.1/4) (2*z.1.2)}

lemma physical_iff (a b c : ℝ) : Phys a b c ↔
    0 < b ∧ cost a b c < 1 ∧
    ((c ≤ b ∧ 0 < q a b c 1) ∨ (b < c ∧ b^2 < a*c)) := by
  unfold Phys
  by_cases hb : 0 < b
  · rcases le_or_gt c b with h|h
    · rw [endpoint hb h]
      simp [h, not_lt.mpr h]
    · rw [interior hb h]
      simp [h, not_le.mpr h]
  · simp [hb]

lemma physMeas : MeasurableSet (body Phys) := by
  unfold body
  simp_rw [physical_iff]
  unfold cost q
  simp only [ofPred_and, ofPred_or]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.union
  all_goals first | apply measurableSet_lt <;> fun_prop | apply measurableSet_le <;> fun_prop

lemma agMeas : MeasurableSet (body AG) := by
  unfold body
  simp_rw [ag_iff]
  unfold cost
  simp only [ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals first | fun_prop | apply measurableSet_lt <;> fun_prop

lemma vertexSlice (x y : ℝ) (hx : 0 < x) :
    volume {a : ℝ | cost a (3*y/4) (2*x) < 1 ∧ (3*y/4)^2 < a*(2*x)} =
    ofReal (1-x*(2*L (3*y/(8*x)))) := by
  have e : {a : ℝ | cost a (3*y/4) (2*x) < 1 ∧ (3*y/4)^2 < a*(2*x)} =
      Ioo ((3*y/4)^2/(2*x)) (1+y-x) := by
    ext a
    simp only [mem_ofPred, mem_Ioo, div_lt_iff₀ (by positivity : 0 < 2*x), cost]
    constructor <;> intro h <;> constructor <;> linarith
  rw [e, volume_Ioo]
  congr 1
  unfold L
  field_simp
  ring

lemma agSlice (x y : ℝ) : volume {a : ℝ | AG a (3*y/4) (2*x)} = V (Ioi 0) x y := by
  simp_rw [ag_iff]
  unfold V
  by_cases hx : 0 < x
  · rw [if_pos hx]
    have h : 3*y/(8*x) ∈ Ioi (0:ℝ) ↔ 0 < 3*y/4 := by
      rw [mem_Ioi, lt_div_iff₀ (by positivity : 0 < 8*x)]
      constructor <;> intro <;> linarith
    by_cases hy : 0 < 3*y/4
    · rw [indicator_of_mem (h.mpr hy)]
      simpa only [hy, show 0 < 2*x by positivity, true_and] using vertexSlice x y hx
    · rw [indicator_of_notMem (mt h.mp hy)]
      simp [hy]
  · simp [hx, show ¬0 < 2*x by linarith]

lemma pSlice (x y : ℝ) : volume {a : ℝ | Phys a (3*y/4) (2*x)} =
    E y x + V (Ioo 0 1) x y := by
  simp_rw [physical_iff]
  have hy : 0 < 3*y/4 ↔ 0 < y := by constructor <;> intro <;> linarith
  have hm (hx : 0 < x) : 3*y/(8*x) ∈ Ioo (0:ℝ) 1 ↔ 0 < y ∧ 3*y/4 < 2*x := by
    simp only [mem_Ioo, lt_div_iff₀ (by positivity : 0 < 8*x),
      div_lt_iff₀ (by positivity : 0 < 8*x)]
    constructor <;> intro <;> constructor <;> linarith
  by_cases h : 0 < y ∧ 3*y/4 < 2*x
  · have hx : 0 < x := by linarith [h.1,h.2]
    unfold E V
    rw [if_neg (show ¬(0 < y ∧ 2*x ≤ 3*y/4) by exact fun e => not_le.mpr h.2 e.2),
      if_pos hx, indicator_of_mem ((hm hx).mpr h), zero_add]
    simpa only [hy, h.1, h.2, not_le.mpr h.2, false_and, false_or, true_and] using vertexSlice x y hx
  have hv : V (Ioo 0 1) x y = 0 := by
    unfold V
    split
    · rename_i hx
      exact indicator_of_notMem (mt (hm hx).mp h) _
    · rfl
  rw [hv, add_zero]
  by_cases hp : 0 < y
  · have hl : 2*x ≤ 3*y/4 := le_of_not_gt fun hg => h ⟨hp,hg⟩
    simp only [E, hy, hp, hl, not_lt.mpr hl, true_and, false_and, or_false, if_true]
    have e : {a : ℝ | cost a (3*y/4) (2*x) < 1 ∧ 0 < q a (3*y/4) (2*x) 1} =
        Ioo (3*y/2-2*x) (1+y-x) := by
      ext a
      simp only [mem_ofPred, mem_Ioo, cost, q, one_pow, mul_one]
      constructor <;> intro <;> constructor <;> linarith
    rw [e, volume_Ioo]
    congr 1
    ring
  · simp [hy,hp,E]

lemma sliceFormula (P : ℝ → ℝ → ℝ → Prop) (h : MeasurableSet (body P)) :
    volume (body P) = ∫⁻ z : ℝ × ℝ, volume {a : ℝ | P a (3*z.1/4) (2*z.2)} :=
  Measure.prod_apply h

theorem volume_AG : volume (body AG) = ofReal ((Jtop - J 0)/9) := by
  have hl : Tendsto J atTop (𝓝 Jtop) := by
    have h : Tendsto (fun v : ℝ => v-2/3) atTop atTop := by
      refine tendsto_atTop.2 fun x => ?_
      filter_upwards [eventually_ge_atTop (x+2/3)] with v hv using by linarith
    exact (Hlim.comp (h.const_mul_atTop (by positivity : 0 < √18))).const_mul _
  have hi : IntegrableOn (fun v => 1 / L v ^ 2) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun v _ => Jderiv v) (fun v _ => by positivity) hl
  rw [sliceFormula _ agMeas]
  simp_rw [agSlice]
  rw [Measure.volume_eq_prod, lintegral_prod_symm (fun z : ℝ × ℝ => V (Ioi 0) z.2 z.1) ((Vmeas (Ioi 0) measurableSet_Ioi).comp
    measurable_swap).aemeasurable, vertexVolume _ measurableSet_Ioi hi, integral_ag]

theorem volume_phys : volume (body Phys) = ofReal ((12 + J 1 - J 0)/9) := by
  have hi : IntegrableOn (fun v => 1 / L v ^ 2) (Ioo 0 1) :=
    (show Continuous (fun v => 1 / L v ^ 2) from continuous_const.div
      (by unfold L; fun_prop) fun v => pow_ne_zero _ (Lpos v).ne').integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
  have he := integral_vertex
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at he
  rw [sliceFormula _ physMeas]
  simp_rw [pSlice]
  rw [Measure.volume_eq_prod, lintegral_add_left (f := fun z : ℝ × ℝ => E z.1 z.2) Emeas, lintegral_prod (fun z : ℝ × ℝ => E z.1 z.2) Emeas.aemeasurable,
      lintegral_prod_symm (fun z : ℝ × ℝ => V (Ioo 0 1) z.2 z.1) ((Vmeas (Ioo 0 1) measurableSet_Ioo).comp measurable_swap).aemeasurable,
      endVolume, vertexVolume _ measurableSet_Ioo hi, he,
      ← ENNReal.ofReal_add (by norm_num) (div_nonneg (sub_nonneg.mpr
        (Jmono.monotone (by norm_num : (0:ℝ) ≤ 1))) (by norm_num))]
  congr 1
  ring
