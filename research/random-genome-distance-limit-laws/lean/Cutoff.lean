/-! Non-Gaussianity for q ≥ 4. The coordinate 0 of the full price is 0,
and that of the target is 1. -/
noncomputable section
namespace GenomeLaw
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
set_option autoImplicit false

section Gaussian
variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}

def form [Fintype ι] (Z : ι → Ω → ℝ) (a : ι → ℝ) : Ω → ℝ :=
  ∑ i, fun ω => a i * Z i ω

lemma form_mgf [Fintype ι] (ind : iIndepFun Z P)
    (std : ∀ i, P.map (Z i) = gaussianReal 0 1) (a : ι → ℝ) (t : ℝ) :
    mgf (form Z a) P t = Real.exp ((∑ i, (a i)^2) * t^2 / 2) := by
  have h : iIndepFun (fun i ω => a i * Z i ω) P :=
    ind.comp (fun i x => a i * x) (fun i => measurable_const_mul _)
  have meas (i : ι) : AEMeasurable (Z i) P :=
    aemeasurable_of_map_neZero (by rw [std]; infer_instance)
  unfold form
  rw [h.mgf_sum₀ (fun i => (meas i).const_mul _), Finset.sum_mul,
      Finset.sum_div, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [mgf_const_mul, mgf_gaussianReal (std i), NNReal.coe_one, mul_pow]
  ring_nf

-- A Gaussian random variable cannot be simultaneously below these two forms.
theorem below_forms [Fintype ι] {a c : ι → ℝ} {X : Ω → ℝ}
    (ind : iIndepFun Z P) (std : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (ha : X ≤ᵐ[P] form Z a) (hc : X ≤ᵐ[P] form Z c)
    (gap : ∑ i, (a i)^2 < ∑ i, (c i)^2)
    (μ : ℝ) (v : ℝ≥0) : P.map X ≠ gaussianReal μ v := by
  intro law
  let : IsProbabilityMeasure P := ind.isProbabilityMeasure
  let d := (∑ i, (c i)^2) - (∑ i, (a i)^2)
  have dp : 0 < d := sub_pos.mpr gap
  let t := (4 * |μ| + 1) / d
  have tp : 0 < t := by unfold t; positivity
  have upper := mgf_mono_of_nonneg ha tp.le (mgf_pos_iff.mp
    (by rw [form_mgf ind std]; exact Real.exp_pos _))
  have lower := mgf_anti_of_nonpos hc (neg_nonpos.mpr tp.le) (mgf_pos_iff.mp
    (by rw [mgf_gaussianReal law]; exact Real.exp_pos _))
  rw [mgf_gaussianReal law, form_mgf ind std, Real.exp_le_exp] at upper
  rw [mgf_gaussianReal law, form_mgf ind std, Real.exp_le_exp] at lower
  have huge : -4 * μ < d * t := by
    rw [show d * t = 4 * |μ| + 1 from mul_div_cancel₀ _ dp.ne']
    linarith [neg_le_abs μ]
  have absurd := mul_lt_mul_of_pos_right huge tp
  unfold d at absurd
  linarith
end Gaussian

section Pair
variable {G : Type} [AddCommGroup G] {b r : G}

-- Extended Y in the list presentation of validity.
def Face (b : G) (y : G → ℝ) : Prop :=
  Valid b y ∧ y 0 = 0 ∧ y b = 1 ∧ ∀ i, y i + y (b-i) = 1

lemma face_of_bounds {y : G → ℝ} (h0 : y 0 = 0) (hb : y b = 1)
    (sym : ∀ i, y i + y (b-i) = 1)
    (lo : ∀ i, i ≠ 0 → 1/3 ≤ y i) (hi : ∀ i, i ≠ b → y i ≤ 2/3) :
    Face b y := by
  have add (i j : G) : y (i+j) ≤ y i + y j := by
    by_cases ei : i = 0
    · simp [ei,h0]
    by_cases ej : j = 0
    · simp [ej,h0]
    by_cases e : i+j = b
    · have a : b-i = j := sub_eq_iff_eq_add'.mpr e.symm
      rw [e, hb, ← sym i, a]
    · linarith [lo i ei, lo j ej, hi (i+j) e]
  have total (l : List G) : y l.sum ≤ (l.map y).sum := by
    induction l with
    | nil => simp [h0]
    | cons a l ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (add a l.sum).trans (by linarith)
  refine ⟨⟨?_, ?_⟩, h0, hb, sym⟩
  · intro i
    change 0 ≤ y i
    by_cases hi : i = 0
    · simp [hi,h0]
    · linarith [lo i hi]
  · intro l hl
    simpa only [hl, hb] using total l

variable [DecidableEq G]
def price (b r : G) (e : ℝ) (i : G) : ℝ :=
  if i = 0 then 0 else if i = b then 1 else
  if i = r then 1/2 + e else if i = b-r then 1/2 - e else 1/2

lemma price_face (hb : b ≠ 0) (hr : r ≠ 0) (hrb : r ≠ b) (hd : r ≠ b-r)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/6) : Face b (price b r e) := by
  have hs : b-r ≠ 0 := sub_ne_zero.mpr hrb.symm
  have ht : b-r ≠ b := by simpa using hr
  apply face_of_bounds
  · simp [price]
  · simp [price,hb]
  · intro i
    by_cases a : i = 0
    · simp [price,a,hb]
    by_cases c : i = b
    · simp [price,c,hb]
    by_cases g : i = r
    · simp [price,g,hr,hrb,hs,ht,hd.symm]; ring
    by_cases k : i = b-r
    · simp [price,k,hr,hrb,hs,ht,hd.symm]; ring
    have o : b-i ≠ 0 := sub_ne_zero.mpr (Ne.symm c)
    have u : b-i ≠ b := by simpa using a
    have w : b-i ≠ r := fun z => k (by rw [← z, sub_sub_cancel])
    have v : b-i ≠ b-r := fun z => g (sub_right_inj.mp z)
    simp [price,a,c,g,k,o,u,w,v]
    ring
  · intro i hi
    unfold price
    split_ifs <;> first | contradiction | linarith
  · intro i hi
    unfold price
    split_ifs <;> first | contradiction | linarith

lemma variance_gap [Fintype G] (hr : r ≠ 0) (hrb : r ≠ b) (hd : r ≠ b-r) :
    ∑ i, (price b r 0 i)^2 < ∑ i, (price b r (1/6) i)^2 := by
  have hs : b-r ≠ 0 := sub_ne_zero.mpr hrb.symm
  have ht : b-r ≠ b := by simpa using hr
  have diff (i : G) : (price b r (1/6) i)^2 - (price b r 0 i)^2 =
      (if i = r then 7/36 else 0) + (if i = b-r then -5/36 else 0) := by
    by_cases h : i = r
    · norm_num [price,h,hr,hrb,hd]
    by_cases k : i = b-r
    · norm_num [price,k,hs,ht,hd.symm]
    simp [price,h,k]
  rw [← sub_pos, ← Finset.sum_sub_distrib]
  simp_rw [diff, Finset.sum_add_distrib]
  norm_num

theorem cutoff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype G]
    {Z : G → Ω → ℝ} {X : Ω → ℝ}
    (hb : b ≠ 0) (hr : r ≠ 0) (hrb : r ≠ b) (hd : r ≠ b-r)
    (ind : iIndepFun Z P) (std : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (below : ∀ y, Face b y → X ≤ᵐ[P] form Z y)
    (μ : ℝ) (v : ℝ≥0) : P.map X ≠ gaussianReal μ v :=
  below_forms ind std
    (below _ (price_face hb hr hrb hd le_rfl (by norm_num)))
    (below _ (price_face hb hr hrb hd (by norm_num) le_rfl))
    (variance_gap hr hrb hd) μ v
end Pair

theorem cutoff_mod {q : ℕ} [NeZero q] (hq : 4 ≤ q)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ZMod q → Ω → ℝ} {X : Ω → ℝ}
    (ind : iIndepFun Z P) (std : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (below : ∀ y, Face (1 : ZMod q) y → X ≤ᵐ[P] form Z y)
    (μ : ℝ) (v : ℝ≥0) : P.map X ≠ gaussianReal μ v := by
  have nz (m : ℕ) (hm : 0 < m) (hs : m < q) : (m : ZMod q) ≠ 0 :=
    fun eq => hs.not_ge (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m q).mp eq))
  have h1 : (1 : ZMod q) ≠ 0 := by simpa using nz 1 (by decide) (by omega)
  have h2 : (2 : ZMod q) ≠ 0 := by simpa using nz 2 (by decide) (by omega)
  have h3 : (3 : ZMod q) ≠ 0 := by simpa using nz 3 (by decide) (by omega)
  have h21 : (2 : ZMod q) ≠ 1 := by
    intro e
    apply h1
    linear_combination e
  have distinct : (2 : ZMod q) ≠ 1-2 := by
    intro e
    apply h3
    linear_combination e
  exact cutoff h1 h2 h21 distinct ind std below μ v

#print axioms cutoff_mod
end GenomeLaw
end
