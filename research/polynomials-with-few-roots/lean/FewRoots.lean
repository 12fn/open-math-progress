import Mathlib

/-
Polynomials with few distinct roots must be large somewhere on the unit circle.

`FewRoots.konyagin_lev` : Conjecture 1 of S. V. Konyagin and V. F. Lev (2002), for every polynomial.
`FewRoots.weighted`     : the form with weights at points of the unit circle (Conjecture 1'' there, for different points).
`FewRoots.Cfg.mean`     : the mean of the maxima on the arcs, weighted with the lengths of the arcs (Theorem 2 of the page).
`FewRoots.sharp`        : the polynomials (X ^ r - 1) ^ m reach the bound.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace FewRoots

/-! ### Tools from measure theory -/

/-- Half of the square of the length of `E` is at most the integral of the distance to the left end. -/
lemma sq_le {a b : ℝ} {E : Set ℝ} (hE : MeasurableSet E) (hab : E ⊆ Ioo a b) :
    volume E ^ 2 ≤ 2 * ∫⁻ s in E, ENNReal.ofReal (s - a) ∧
    volume E ^ 2 ≤ 2 * ∫⁻ s in E, ENNReal.ofReal (b - s) := by
  set μ := volume.restrict E with hμ
  have hfin : volume E < ⊤ := (measure_mono hab).trans_lt (by simp)
  have : IsFiniteMeasure μ := ⟨by simpa [hμ] using hfin⟩
  have m1 : Measurable (Function.uncurry fun s s' : ℝ => (Iio s).indicator (fun _ => (1 : ℝ≥0∞)) s') := by
    have : (Function.uncurry fun s s' : ℝ => (Iio s).indicator (fun _ => (1 : ℝ≥0∞)) s')
        = {p : ℝ × ℝ | p.2 < p.1}.indicator (fun _ => 1) := by
      ext ⟨s, s'⟩; simp [indicator]
    rw [this]
    exact measurable_const.indicator (measurableSet_lt measurable_snd measurable_fst)
  have e1 : ∀ s, ∫⁻ s', (Iio s).indicator (fun _ => (1 : ℝ≥0∞)) s' ∂μ = μ (Iio s) := fun s => by
    rw [lintegral_indicator measurableSet_Iio]; simp
  have e2 : ∀ s', ∫⁻ s, (Iio s).indicator (fun _ => (1 : ℝ≥0∞)) s' ∂μ = μ (Ioi s') := fun s' => by
    have : (fun s => (Iio s).indicator (fun _ => (1 : ℝ≥0∞)) s') = (Ioi s').indicator (fun _ => 1) := by
      ext s; simp [indicator]
    rw [this, lintegral_indicator measurableSet_Ioi]; simp
  have sw : ∫⁻ s, μ (Iio s) ∂μ = ∫⁻ s, μ (Ioi s) ∂μ := by
    simp_rw [← e1, ← e2]
    exact lintegral_lintegral_swap m1.aemeasurable
  have meas1 : Measurable fun s => μ (Iio s) := by
    simp_rw [← e1]; exact m1.lintegral_prod_right'
  have tot : volume E ^ 2 = ∫⁻ s, (μ (Iio s) + μ (Ioi s)) ∂μ := by
    have : ∀ s, μ (Iio s) + μ (Ioi s) = volume E := fun s => by
      rw [← measure_union (by simp [Set.disjoint_left]; intro x hx; exact hx.le) measurableSet_Ioi, Iio_union_Ioi]
      have h0 : μ {s} = 0 := by
        have : μ ≤ volume := Measure.restrict_le_self
        exact le_antisymm ((this _).trans (by simp)) bot_le
      have := measure_add_measure_compl (μ := μ) (measurableSet_singleton s)
      rw [h0, zero_add] at this
      rw [this]; simp [hμ]
    simp_rw [this]
    simp [hμ, sq]
  rw [lintegral_add_left meas1] at tot
  constructor
  · rw [← sw, ← two_mul] at tot
    rw [tot]
    gcongr 2 * ?_
    refine setLIntegral_mono' hE fun s hs => ?_
    calc μ (Iio s) = volume (Iio s ∩ E) := by rw [hμ, Measure.restrict_apply measurableSet_Iio]
      _ ≤ volume (Ioo a s) := measure_mono fun x hx => ⟨(hab hx.2).1, hx.1⟩
      _ = _ := by simp
  · rw [sw, ← two_mul] at tot
    rw [tot]
    gcongr 2 * ?_
    refine setLIntegral_mono' hE fun s hs => ?_
    calc μ (Ioi s) = volume (Ioi s ∩ E) := by rw [hμ, Measure.restrict_apply measurableSet_Ioi]
      _ ≤ volume (Ioo s b) := measure_mono fun x hx => ⟨hx.1, (hab hx.2).2⟩
      _ = _ := by simp

/-- Layer cake with a weight. -/
lemma cake {S : Set ℝ} {g : ℝ → ℝ} (hg : Measurable g) {W : ℝ → ℝ≥0∞} (hW : Measurable W) :
    ∫⁻ s in S, ENNReal.ofReal (g s) * W s = ∫⁻ t in Ioi (0:ℝ), ∫⁻ s in S ∩ {s | t < g s}, W s := by
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 < g p.1} := measurableSet_lt measurable_snd (hg.comp measurable_fst)
  have m : Measurable (Function.uncurry fun s t : ℝ => (if t < g s then W s else 0)) := by
    have : (Function.uncurry fun s t : ℝ => (if t < g s then W s else 0))
        = {p : ℝ × ℝ | p.2 < g p.1}.indicator (fun p => W p.1) := by
      ext ⟨s, t⟩; simp [indicator]
    rw [this]
    exact (hW.comp measurable_fst).indicator hset
  have h1 : ∀ s, ENNReal.ofReal (g s) * W s = ∫⁻ t in Ioi (0:ℝ), (if t < g s then W s else 0) := fun s => by
    have : (fun t : ℝ => (if t < g s then W s else 0)) = (Iio (g s)).indicator (fun _ => W s) := by
      ext t; simp [indicator]
    rw [this, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      setLIntegral_const, mul_comm, Iio_inter_Ioi]
    simp
  simp_rw [h1]
  rw [lintegral_lintegral_swap m.aemeasurable]
  refine lintegral_congr fun t => ?_
  have hm : MeasurableSet {s | t < g s} := measurableSet_lt measurable_const hg
  have : (fun s : ℝ => (if t < g s then W s else 0)) = {s | t < g s}.indicator W := by
    ext s; simp [indicator]
  rw [this, lintegral_indicator hm, Measure.restrict_restrict hm, inter_comm]

/-- Change of the order in a triangle. -/
lemma tri {a b : ℝ} {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in Ioo a b, ∫⁻ s in Ioo x b, F s = ∫⁻ s in Ioo a b, F s * ENNReal.ofReal (s - a) ∧
    ∫⁻ x in Ioo a b, ∫⁻ s in Ioo a x, F s = ∫⁻ s in Ioo a b, F s * ENNReal.ofReal (b - s) := by
  have m1 : Measurable (Function.uncurry fun x s : ℝ => (if x < s then F s else 0)) := by
    have : (Function.uncurry fun x s : ℝ => (if x < s then F s else 0))
        = {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => F p.2) := by
      ext ⟨s, t⟩; simp [indicator]
    rw [this]
    exact (hF.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  have m2 : Measurable (Function.uncurry fun x s : ℝ => (if s < x then F s else 0)) := by
    have : (Function.uncurry fun x s : ℝ => (if s < x then F s else 0))
        = {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => F p.2) := by
      ext ⟨s, t⟩; simp [indicator]
    rw [this]
    exact (hF.comp measurable_snd).indicator (measurableSet_lt measurable_snd measurable_fst)
  constructor
  · calc _ = ∫⁻ x in Ioo a b, ∫⁻ s in Ioo a b, (if x < s then F s else 0) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
          have : (fun s : ℝ => (if x < s then F s else 0)) = (Ioi x).indicator F := by ext s; simp [indicator]
          simp only [this]
          rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
          congr 2; ext s; simp only [mem_Ioo, mem_inter_iff, mem_Ioi]
          exact ⟨fun h => ⟨h.1, hx.1.trans h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      _ = ∫⁻ s in Ioo a b, ∫⁻ x in Ioo a b, (if x < s then F s else 0) := lintegral_lintegral_swap m1.aemeasurable
      _ = _ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
          have : (fun x : ℝ => (if x < s then F s else 0)) = (Iio s).indicator (fun _ => F s) := by
            ext x; simp [indicator]
          simp only [this]
          rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, setLIntegral_const]
          have : Iio s ∩ Ioo a b = Ioo a s := by
            ext x; simp only [mem_Ioo, mem_inter_iff, mem_Iio]
            exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hs.2⟩⟩
          rw [this]; simp
  · calc _ = ∫⁻ x in Ioo a b, ∫⁻ s in Ioo a b, (if s < x then F s else 0) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
          have : (fun s : ℝ => (if s < x then F s else 0)) = (Iio x).indicator F := by ext s; simp [indicator]
          simp only [this]
          rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
          congr 2; ext s; simp only [mem_Ioo, mem_inter_iff, mem_Iio]
          exact ⟨fun h => ⟨h.2, h.1, h.2.trans hx.2⟩, fun h => ⟨h.2.1, h.1⟩⟩
      _ = ∫⁻ s in Ioo a b, ∫⁻ x in Ioo a b, (if s < x then F s else 0) := lintegral_lintegral_swap m2.aemeasurable
      _ = _ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
          have : (fun x : ℝ => (if s < x then F s else 0)) = (Ioi s).indicator (fun _ => F s) := by
            ext x; simp [indicator]
          simp only [this]
          rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, setLIntegral_const]
          have : Ioi s ∩ Ioo a b = Ioo s b := by
            ext x; simp only [mem_Ioo, mem_inter_iff, mem_Ioi]
            exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs.1.trans h.1, h.2⟩⟩
          rw [this]; simp

/-- One arc: `u` has the decreasing derivative `g` and is at most `M`. -/
lemma arc {a b M : ℝ} {u g : ℝ → ℝ} (hg : Measurable g) (hu : ∀ x ∈ Ioo a b, HasDerivAt u (g x) x)
    (hc : ContinuousOn g (Ioo a b)) (hanti : AntitoneOn g (Ioo a b)) (hM : ∀ x ∈ Ioo a b, u x ≤ M) :
    ∫⁻ t in Ioi (0:ℝ), (volume (Ioo a b ∩ {s | t < g s}) ^ 2 + volume (Ioo a b ∩ {s | t < -g s}) ^ 2)
      ≤ 2 * ∫⁻ x in Ioo a b, ENNReal.ofReal (M - u x) := by
  -- the integral of the slope over a compact piece
  have ftc : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → (∀ s ∈ Ioo x y, 0 ≤ g s) →
      ∫⁻ s in Ioo x y, ENNReal.ofReal (g s) = ENNReal.ofReal (u y - u x) := by
    intro x hx y hy hxy hpos
    have hsub : Icc x y ⊆ Ioo a b := fun s hs => ⟨hx.1.trans_le hs.1, hs.2.trans_lt hy.2⟩
    have hint : IntervalIntegrable g volume x y := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hxy]; exact hc.mono hsub
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hu s (hsub (by rwa [uIcc_of_le hxy] at hs))) hint,
      intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (hint.1).mono_set Ioo_subset_Ioc_self
    · exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hpos)
  have ftc' : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → (∀ s ∈ Ioo x y, 0 ≤ -g s) →
      ∫⁻ s in Ioo x y, ENNReal.ofReal (-g s) = ENNReal.ofReal (u x - u y) := by
    intro x hx y hy hxy hpos
    have hsub : Icc x y ⊆ Ioo a b := fun s hs => ⟨hx.1.trans_le hs.1, hs.2.trans_lt hy.2⟩
    have hint : IntervalIntegrable (fun s => -g s) volume x y := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hxy]; exact (hc.mono hsub).neg
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -u s)
      (fun s hs => (hu s (hsub (by rwa [uIcc_of_le hxy] at hs))).neg) hint
    rw [show u x - u y = -u y - -u x by ring, ← this,
      intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (hint.1).mono_set Ioo_subset_Ioc_self
    · exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hpos)
  -- from x to y with y < b
  have up : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y →
      ∫⁻ s in Ioo x y, ENNReal.ofReal (g s) ≤ ENNReal.ofReal (M - u x) := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Ioo a b := fun s hs => ⟨hx.1.trans_le hs.1, hs.2.trans_lt hy.2⟩
    by_cases hy0 : 0 ≤ g y
    · rw [ftc x hx y hy hxy fun s hs => hy0.trans
        (hanti (hsub (Ioo_subset_Icc_self hs)) hy hs.2.le)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hM y hy])
    by_cases hx0 : g x ≤ 0
    · rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioo fun s hs =>
        ENNReal.ofReal_of_nonpos ((hanti hx (hsub (Ioo_subset_Icc_self hs)) hs.1.le).trans hx0)]
      simp
    push Not at hy0 hx0
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' hxy (hc.mono hsub) ⟨hy0.le, hx0.le⟩
    have hcm := hsub hc1
    have split : Ioo x y ⊆ Ioo x c ∪ Icc c y := fun s hs => by
      rcases lt_or_ge s c with h | h
      · exact Or.inl ⟨hs.1, h⟩
      · exact Or.inr ⟨h, hs.2.le⟩
    calc _ ≤ ∫⁻ s in Ioo x c ∪ Icc c y, ENNReal.ofReal (g s) := lintegral_mono_set split
      _ ≤ (∫⁻ s in Ioo x c, ENNReal.ofReal (g s)) + ∫⁻ s in Icc c y, ENNReal.ofReal (g s) := lintegral_union_le _ _ _
      _ = ENNReal.ofReal (u c - u x) + 0 := by
          congr 1
          · exact ftc x hx c hcm hc1.1 fun s hs => by
              rw [← hc2]; exact hanti (hsub ⟨hs.1.le, hs.2.le.trans hc1.2⟩) hcm hs.2.le
          · rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Icc fun s hs =>
              ENNReal.ofReal_of_nonpos ((hanti hcm (hsub ⟨hc1.1.trans hs.1, hs.2⟩) hs.1).trans hc2.le)]
            simp
      _ ≤ _ := by rw [add_zero]; exact ENNReal.ofReal_le_ofReal (by linarith [hM c hcm])
  have dn : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, y ≤ x →
      ∫⁻ s in Ioo y x, ENNReal.ofReal (-g s) ≤ ENNReal.ofReal (M - u x) := by
    intro x hx y hy hxy
    have hsub : Icc y x ⊆ Ioo a b := fun s hs => ⟨hy.1.trans_le hs.1, hs.2.trans_lt hx.2⟩
    by_cases hy0 : g y ≤ 0
    · rw [ftc' y hy x hx hxy fun s hs => neg_nonneg.2
        ((hanti hy (hsub (Ioo_subset_Icc_self hs)) hs.1.le).trans hy0)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hM y hy])
    by_cases hx0 : 0 ≤ g x
    · rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioo fun s hs =>
        ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hx0.trans (hanti (hsub (Ioo_subset_Icc_self hs)) hx hs.2.le)))]
      simp
    push Not at hy0 hx0
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' hxy (hc.mono hsub) ⟨hx0.le, hy0.le⟩
    have hcm := hsub hc1
    have split : Ioo y x ⊆ Icc y c ∪ Ioo c x := fun s hs => by
      rcases le_or_gt s c with h | h
      · exact Or.inl ⟨hs.1.le, h⟩
      · exact Or.inr ⟨h, hs.2⟩
    calc _ ≤ ∫⁻ s in Icc y c ∪ Ioo c x, ENNReal.ofReal (-g s) := lintegral_mono_set split
      _ ≤ (∫⁻ s in Icc y c, ENNReal.ofReal (-g s)) + ∫⁻ s in Ioo c x, ENNReal.ofReal (-g s) := lintegral_union_le _ _ _
      _ = 0 + ENNReal.ofReal (u c - u x) := by
          congr 1
          · rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Icc fun s hs =>
              ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hc2.symm.le.trans (hanti (hsub ⟨hs.1, hs.2.trans hc1.2⟩) hcm hs.2)))]
            simp
          · exact ftc' c hcm x hx hc1.2 fun s hs => by
              rw [neg_nonneg, ← hc2]; exact hanti hcm (hsub ⟨hc1.1.trans hs.1.le, hs.2.le⟩) hs.1.le
      _ ≤ _ := by rw [zero_add]; exact ENNReal.ofReal_le_ofReal (by linarith [hM c hcm])
  -- let y tend to the end of the arc
  have up' : ∀ x ∈ Ioo a b, ∫⁻ s in Ioo x b, ENNReal.ofReal (g s) ≤ ENNReal.ofReal (M - u x) := by
    intro x hx
    obtain ⟨y, hy1, hy2, hy3⟩ := exists_seq_strictMono_tendsto' hx.2
    have : Ioo x b = ⋃ n, Ioo x (y n) := by
      ext s; simp only [mem_Ioo, mem_iUnion]
      refine ⟨fun h => ?_, fun ⟨n, h⟩ => ⟨h.1, h.2.trans (hy2 n).2⟩⟩
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hy3).1 s h.2).exists
      exact ⟨n, h.1, hn⟩
    rw [this, setLIntegral_iUnion_of_directed]
    · exact iSup_le fun n => up x hx (y n) ⟨hx.1.trans (hy2 n).1, (hy2 n).2⟩ (hy2 n).1.le
    · exact Monotone.directed_le fun m n h => Ioo_subset_Ioo_right (hy1.monotone h)
  have dn' : ∀ x ∈ Ioo a b, ∫⁻ s in Ioo a x, ENNReal.ofReal (-g s) ≤ ENNReal.ofReal (M - u x) := by
    intro x hx
    obtain ⟨y, hy1, hy2, hy3⟩ := exists_seq_strictAnti_tendsto' hx.1
    have : Ioo a x = ⋃ n, Ioo (y n) x := by
      ext s; simp only [mem_Ioo, mem_iUnion]
      refine ⟨fun h => ?_, fun ⟨n, h⟩ => ⟨(hy2 n).1.trans h.1, h.2⟩⟩
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hy3).2 s h.1).exists
      exact ⟨n, hn, h.2⟩
    rw [this, setLIntegral_iUnion_of_directed]
    · exact iSup_le fun n => dn x hx (y n) ⟨(hy2 n).1, (hy2 n).2.trans hx.2⟩ (hy2 n).2.le
    · exact Monotone.directed_le fun m n h => Ioo_subset_Ioo_left (hy1.antitone h)
  -- only one of the two is not zero
  have both : ∀ x ∈ Ioo a b, (∫⁻ s in Ioo x b, ENNReal.ofReal (g s)) + ∫⁻ s in Ioo a x, ENNReal.ofReal (-g s)
      ≤ ENNReal.ofReal (M - u x) := by
    intro x hx
    rcases le_total 0 (g x) with h | h
    · rw [setLIntegral_congr_fun (s := Ioo a x) (g := fun _ => 0) measurableSet_Ioo fun s hs =>
        ENNReal.ofReal_of_nonpos (neg_nonpos.2 (h.trans (hanti ⟨hs.1, hs.2.trans hx.2⟩ hx hs.2.le)))]
      simpa using up' x hx
    · rw [setLIntegral_congr_fun (s := Ioo x b) (g := fun _ => 0) measurableSet_Ioo fun s hs =>
        ENNReal.ofReal_of_nonpos ((hanti hx ⟨hx.1.trans hs.1, hs.2⟩ hs.1.le).trans h)]
      simpa using dn' x hx
  have mg : Measurable fun s => ENNReal.ofReal (g s) := hg.ennreal_ofReal
  have mg' : Measurable fun s => ENNReal.ofReal (-g s) := hg.neg.ennreal_ofReal
  have W1 : Measurable fun s => ENNReal.ofReal (s - a) := by fun_prop
  have W2 : Measurable fun s => ENNReal.ofReal (b - s) := by fun_prop
  have hsum : (∫⁻ s in Ioo a b, ENNReal.ofReal (g s) * ENNReal.ofReal (s - a))
      + (∫⁻ s in Ioo a b, ENNReal.ofReal (-g s) * ENNReal.ofReal (b - s))
      ≤ ∫⁻ x in Ioo a b, ENNReal.ofReal (M - u x) := by
    rw [← (tri mg).1, ← (tri mg').2]
    refine (le_lintegral_add _ _).trans ?_
    exact setLIntegral_mono' measurableSet_Ioo both
  refine le_trans ?_ (mul_le_mul_right hsum 2)
  rw [cake hg W1, cake (g := fun s => -g s) hg.neg W2]
  have A1 : ∀ t : ℝ, MeasurableSet (Ioo a b ∩ {s | t < g s}) := fun t =>
    measurableSet_Ioo.inter (measurableSet_lt measurable_const hg)
  have A2 : ∀ t : ℝ, MeasurableSet (Ioo a b ∩ {s | t < -g s}) := fun t =>
    measurableSet_Ioo.inter (measurableSet_lt measurable_const hg.neg)
  have mono1 : Measurable fun t : ℝ => volume (Ioo a b ∩ {s | t < g s}) ^ 2 := by
    refine Measurable.pow_const (Antitone.measurable fun t t' h => measure_mono ?_) 2
    exact inter_subset_inter_right _ fun s (hs : t' < g s) => h.trans_lt hs
  rw [lintegral_add_left mono1, mul_add]
  refine add_le_add ?_ ?_
  · rw [← lintegral_const_mul' _ _ (by simp)]
    exact lintegral_mono fun t => (sq_le (A1 t) inter_subset_left).1
  · rw [← lintegral_const_mul' _ _ (by simp)]
    exact lintegral_mono fun t => (sq_le (A2 t) inter_subset_left).2

/-! ### The slope on the arcs -/

/-- The cotangent. -/
noncomputable def ct (x : ℝ) : ℝ := cos x / sin x

lemma measurable_ct : Measurable ct := measurable_cos.div measurable_sin

lemma ct_lt {x y : ℝ} (h : x < y) (h' : y - x < π) (hs : 0 < sin x * sin y) : ct y < ct x := by
  have hx : sin x ≠ 0 := left_ne_zero_of_mul hs.ne'
  have hy : sin y ≠ 0 := right_ne_zero_of_mul hs.ne'
  have : ct x - ct y = sin (y - x) / (sin x * sin y) := by
    rw [ct, ct, sin_sub]; field_simp
  have : 0 < ct x - ct y := by
    rw [this]; exact div_pos (sin_pos_of_pos_of_lt_pi (by linarith) h') hs
  linarith

/-- The angles `a 0 < … < a (r-1) < a r = a 0 + 2π` and the positive weights with sum 1. -/
structure Cfg (r : ℕ) (a w : ℕ → ℝ) : Prop where
  pos : 0 < r
  lt : ∀ k < r, a k < a (k + 1)
  last : a r = a 0 + 2 * π
  w_pos : ∀ j < r, 0 < w j
  sum : ∑ j ∈ Finset.range r, w j = 1

/-- Twice the slope of the potential. -/
noncomputable def slope (r : ℕ) (a w : ℕ → ℝ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range r, w j * ct ((x - a j) / 2)

lemma measurable_slope (r : ℕ) (a w : ℕ → ℝ) : Measurable (slope r a w) := by
  unfold slope
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  exact (measurable_ct.comp (by fun_prop)).const_mul _

namespace Cfg
variable {r : ℕ} {a w : ℕ → ℝ}

lemma mono (C : Cfg r a w) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) : a i ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih (by omega)).trans (C.lt n (by omega)).le

lemma sin_sign (C : Cfg r a w) {k j : ℕ} (hk : k < r) (hj : j < r) {x : ℝ} (hx : x ∈ Ioo (a k) (a (k + 1))) :
    (j ≤ k ∧ 0 < sin ((x - a j) / 2)) ∨ (k < j ∧ sin ((x - a j) / 2) < 0) := by
  have h0 : a 0 ≤ a k := C.mono (Nat.zero_le _) hk.le
  have h1 : a (k + 1) ≤ a r := C.mono hk le_rfl
  have h2 : a 0 ≤ a j := C.mono (Nat.zero_le _) hj.le
  have h3 : a j < a r := (C.lt j hj).trans_le (C.mono hj le_rfl)
  have h4 := C.last
  rcases Nat.lt_or_ge k j with h | h
  · refine Or.inr ⟨h, sin_neg_of_neg_of_neg_pi_lt ?_ ?_⟩
    · have := C.mono (i := k + 1) h hj.le; linarith [hx.2]
    · linarith [hx.1]
  · refine Or.inl ⟨h, sin_pos_of_pos_of_lt_pi ?_ ?_⟩
    · have := C.mono h hk.le; linarith [hx.1]
    · linarith [hx.2]

lemma sin_ne (C : Cfg r a w) {k j : ℕ} (hk : k < r) (hj : j < r) {x : ℝ} (hx : x ∈ Ioo (a k) (a (k + 1))) :
    sin ((x - a j) / 2) ≠ 0 := by
  rcases C.sin_sign hk hj hx with h | h
  · exact h.2.ne'
  · exact h.2.ne

lemma sub_Ioo (C : Cfg r a w) {k : ℕ} (hk : k < r) : Ioo (a k) (a (k + 1)) ⊆ Ioo (a 0) (a 0 + 2 * π) := by
  rw [← C.last]
  exact Ioo_subset_Ioo (C.mono (Nat.zero_le _) hk.le) (C.mono hk le_rfl)

lemma strictAntiOn (C : Cfg r a w) {k : ℕ} (hk : k < r) : StrictAntiOn (slope r a w) (Ioo (a k) (a (k + 1))) := by
  intro x hx y hy hxy
  refine Finset.sum_lt_sum_of_nonempty (by simpa using C.pos.ne') fun j hj => ?_
  rw [Finset.mem_range] at hj
  refine mul_lt_mul_of_pos_left (ct_lt (by linarith) ?_ ?_) (C.w_pos j hj)
  · have h1 := (C.sub_Ioo hk hx).1; have h2 := (C.sub_Ioo hk hy).2; linarith
  · rcases C.sin_sign hk hj hx with h | h <;> rcases C.sin_sign hk hj hy with h' | h'
    · exact mul_pos h.2 h'.2
    · omega
    · omega
    · exact mul_pos_of_neg_of_neg h.2 h'.2

lemma continuousOn (C : Cfg r a w) {k : ℕ} (hk : k < r) : ContinuousOn (slope r a w) (Ioo (a k) (a (k + 1))) := by
  unfold slope ct
  refine continuousOn_finsetSum _ fun j hj => ContinuousOn.mul continuousOn_const ?_
  rw [Finset.mem_range] at hj
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => C.sin_ne hk hj hx

/-- The arcs cover everything up to finitely many points. -/
lemma cover (C : Cfg r a w) : Ioo (a 0) (a 0 + 2 * π) ⊆
    (a '' (Finset.range (r + 1) : Set ℕ)) ∪ ⋃ k ∈ Finset.range r, Ioo (a k) (a (k + 1)) := by
  intro x hx
  by_contra h
  simp only [mem_union, mem_iUnion, mem_image, Finset.coe_range, mem_Iio, not_or, not_exists, not_and, exists_prop,
    Finset.mem_range] at h
  have : ∀ k ≤ r, a k < x := by
    intro k hk
    induction k with
    | zero => exact hx.1
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := h.2 n (by omega)
      have h3 := h.1 (n + 1) (by omega)
      by_contra h4
      exact h2 ⟨h1, lt_of_le_of_ne (not_lt.1 h4) (Ne.symm h3)⟩
  have h1 := this r le_rfl
  rw [C.last] at h1
  linarith [hx.2]

lemma null_atoms (r : ℕ) (a : ℕ → ℝ) : volume (a '' (Finset.range (r + 1) : Set ℕ)) = 0 :=
  ((Finset.finite_toSet _).image a).measure_zero _

lemma disj (C : Cfg r a w) : (Finset.range r : Set ℕ).PairwiseDisjoint fun k => Ioo (a k) (a (k + 1)) := by
  have key : ∀ i j, i < j → j < r → Disjoint (Ioo (a i) (a (i + 1))) (Ioo (a j) (a (j + 1))) := by
    intro i j hij hj
    rw [Set.disjoint_left]
    intro x hx hx'
    have := C.mono (i := i + 1) hij hj.le
    linarith [hx.2, hx'.1]
  intro i hi j hj hij
  simp only [Finset.coe_range, mem_Iio] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hj
  · exact (key j i h hi).symm

/-- The slope takes each value on a set of measure 0. -/
lemma null_level (C : Cfg r a w) (c : ℝ) : volume (Ioo (a 0) (a 0 + 2 * π) ∩ {x | slope r a w x = c}) = 0 := by
  refine measure_mono_null (t := (a '' (Finset.range (r + 1) : Set ℕ)) ∪
    ⋃ k ∈ Finset.range r, (Ioo (a k) (a (k + 1)) ∩ {x | slope r a w x = c})) ?_ ?_
  · rintro x ⟨hx, hx'⟩
    rcases C.cover hx with h | h
    · exact Or.inl h
    · right
      simp only [mem_iUnion] at h ⊢
      obtain ⟨k, hk, hk'⟩ := h
      exact ⟨k, hk, hk', hx'⟩
  · refine measure_union_null (null_atoms r a) ((measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun k hk => ?_)
    refine Set.Subsingleton.measure_zero ?_ _
    intro x hx y hy
    exact (C.strictAntiOn (Finset.mem_range.1 hk)).injOn hx.1 hy.1 (hx.2.trans hy.2.symm)

end Cfg

/-! ### The lemma about lengths -/

/-- The function `F` of the page, with positive real part in the disc. -/
noncomputable def F (r : ℕ) (a w : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range r, (w j : ℂ) * ((Complex.exp (a j * Complex.I) + z) / (Complex.exp (a j * Complex.I) - z))

lemma frac_circle (a x : ℝ) (h : sin ((x - a) / 2) ≠ 0) :
    (Complex.exp (a * Complex.I) + Complex.exp (x * Complex.I)) / (Complex.exp (a * Complex.I) - Complex.exp (x * Complex.I))
      = Complex.I * (ct ((x - a) / 2) : ℂ) := by
  have e1 : Complex.exp (a * Complex.I) = Complex.exp (((x + a) / 2 : ℝ) * Complex.I) * Complex.exp (-(((x - a) / 2 : ℝ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (x * Complex.I) = Complex.exp (((x + a) / 2 : ℝ) * Complex.I) * Complex.exp (((x - a) / 2 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h' : Complex.sin (((x - a) / 2 : ℝ) : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast h
  have c1 : Complex.exp (((x - a) / 2 : ℝ) * Complex.I) = Complex.cos ((x - a) / 2 : ℝ) + Complex.sin ((x - a) / 2 : ℝ) * Complex.I :=
    Complex.exp_mul_I _
  have c2 : Complex.exp (-(((x - a) / 2 : ℝ) * Complex.I)) = Complex.cos ((x - a) / 2 : ℝ) - Complex.sin ((x - a) / 2 : ℝ) * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hne := Complex.exp_ne_zero (((x + a) / 2 : ℝ) * Complex.I)
  have ce : ((ct ((x - a) / 2) : ℝ) : ℂ) = Complex.cos ((x - a) / 2 : ℝ) / Complex.sin ((x - a) / 2 : ℝ) := by
    rw [ct, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_cos]
  rw [e1, e2, c1, c2, ce]
  generalize Complex.exp (((x + a) / 2 : ℝ) * Complex.I) = E at *
  generalize Complex.sin (((x - a) / 2 : ℝ) : ℂ) = S at *
  generalize Complex.cos (((x - a) / 2 : ℝ) : ℂ) = K at *
  rw [show E * (K - S * Complex.I) + E * (K + S * Complex.I) = E * (2 * K) by ring,
    show E * (K - S * Complex.I) - E * (K + S * Complex.I) = E * (-2 * S * Complex.I) by ring,
    mul_div_mul_left _ _ hne, div_eq_iff (by simp [h', Complex.I_ne_zero])]
  field_simp
  linear_combination K * Complex.I_sq

lemma re_frac {e z : ℂ} (he : ‖e‖ = 1) (hz : ‖z‖ < 1) : 0 < ((e + z) / (e - z)).re := by
  have hne : e - z ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at he; linarith
  have hn : 0 < Complex.normSq (e - z) := Complex.normSq_pos.2 hne
  have h1 : Complex.normSq e = 1 := by rw [Complex.normSq_eq_norm_sq, he]; norm_num
  have h2 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [Complex.div_re, ← add_div]
  apply div_pos _ hn
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im] at *
  nlinarith

lemma norm_e (x : ℝ) : ‖Complex.exp (x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

namespace Cfg
variable {r : ℕ} {a w : ℕ → ℝ}

lemma F_re (C : Cfg r a w) {z : ℂ} (hz : ‖z‖ < 1) : 0 < (F r a w z).re := by
  rw [F, Complex.re_sum]
  refine Finset.sum_pos (fun j hj => ?_) (by simpa using C.pos.ne')
  rw [Complex.re_ofReal_mul]
  exact mul_pos (C.w_pos j (Finset.mem_range.1 hj)) (re_frac (norm_e _) hz)

lemma F_zero (C : Cfg r a w) : F r a w 0 = 1 := by
  simp only [F, add_zero, sub_zero]
  rw [Finset.sum_congr rfl fun j _ => by rw [div_self (Complex.exp_ne_zero _), mul_one]]
  rw [← Complex.ofReal_sum, C.sum, Complex.ofReal_one]

lemma F_diffAt {z : ℂ} (hz : ∀ j < r, Complex.exp (a j * Complex.I) - z ≠ 0) :
    DifferentiableAt ℂ (F r a w) z := by
  unfold F
  refine DifferentiableAt.fun_sum fun j hj => ?_
  exact (DifferentiableAt.div (by fun_prop) (by fun_prop) (hz j (Finset.mem_range.1 hj))).const_mul _

lemma F_circle {x : ℝ} (hx : ∀ j < r, sin ((x - a j) / 2) ≠ 0) :
    F r a w (Complex.exp (x * Complex.I)) = Complex.I * (slope r a w x : ℂ) := by
  rw [F, slope, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [frac_circle _ _ (hx j (Finset.mem_range.1 hj))]
  push_cast; ring

/-- Mean value property for the angle, on a smaller circle. -/
lemma mean_arg (C : Cfg r a w) (c : ℝ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∫ x in a 0..a 0 + 2 * π, Complex.arg (F r a w (circleMap 0 ρ x) - c * Complex.I)
      = 2 * π * Complex.arg (1 - c * Complex.I) := by
  have hρ : |ρ| = ρ := abs_of_pos h0
  have hd : ∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ (fun z => Complex.log (F r a w z - c * Complex.I)) z := by
    intro z hz
    refine DifferentiableAt.clog ((F_diffAt fun j _ h => ?_).sub_const _) (Or.inl ?_)
    · rw [sub_eq_zero] at h; rw [← h, norm_e] at hz; exact lt_irrefl _ hz
    · simpa using C.F_re hz
  have hmem : ∀ x, ‖circleMap 0 ρ x‖ < 1 := fun x => by simpa [hρ] using h1
  have key : Real.circleAverage (fun z => Complex.log (F r a w z - c * Complex.I)) 0 ρ
      = Complex.log (F r a w 0 - c * Complex.I) := by
    apply DiffContOnCl.circleAverage
    apply DifferentiableOn.diffContOnCl
    intro z hz
    refine (hd z ?_).differentiableWithinAt
    have := Metric.closure_ball_subset_closedBall hz
    rw [mem_closedBall_zero_iff, hρ] at this
    linarith
  rw [Real.circleAverage_def, C.F_zero] at key
  have hcont : Continuous fun x => Complex.log (F r a w (circleMap 0 ρ x) - c * Complex.I) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    exact ContinuousAt.comp (f := circleMap 0 ρ) (hd _ (hmem x)).continuousAt (continuous_circleMap 0 ρ).continuousAt
  have im1 := Complex.imCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 (2 * π))
  have key2 : ∫ x in (0:ℝ)..2 * π, Complex.log (F r a w (circleMap 0 ρ x) - c * Complex.I)
      = ((2 * π : ℝ) : ℂ) * Complex.log (1 - c * Complex.I) := by
    rw [← key, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
  have per : Function.Periodic (fun x => Complex.arg (F r a w (circleMap 0 ρ x) - c * Complex.I)) (2 * π) := by
    intro x; simp only [periodic_circleMap 0 ρ x]
  rw [per.intervalIntegral_add_eq (a 0) 0, zero_add]
  rw [key2] at im1
  simp only [Complex.imCLM_apply, Complex.log_im, Complex.im_ofReal_mul] at im1
  exact im1

lemma arg_one_sub (c : ℝ) : Complex.arg (1 - c * Complex.I) = -arctan c := by
  rw [Complex.arg_of_re_nonneg (by simp), ← arctan_neg, arctan_eq_arcsin]
  congr 1
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

/-- The set where the slope is above `c`. -/
def up (r : ℕ) (a w : ℕ → ℝ) (c : ℝ) : Set ℝ := Ioo (a 0) (a 0 + 2 * π) ∩ {x | c < slope r a w x}

/-- **The lemma about lengths.** -/
lemma length_up (C : Cfg r a w) (c : ℝ) : volume.real (up r a w c) = π - 2 * arctan c := by
  set I := Ioo (a 0) (a 0 + 2 * π) with hI
  set S : Set ℝ := {x | c < slope r a w x} with hS
  have mS : MeasurableSet S := measurableSet_lt measurable_const (measurable_slope r a w)
  have hle : a 0 ≤ a 0 + 2 * π := by linarith [pi_pos]
  let ρ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have ρ0 : ∀ n, 0 < ρ n := fun n => by
    have : (1:ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    simp only [ρ]; linarith
  have ρ1 : ∀ n, ρ n < 1 := fun n => by
    have : (0:ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    simp only [ρ]; linarith
  have ρt : Filter.Tendsto ρ Filter.atTop (nhds 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n : ℕ => (1:ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds (1 - 0)) := by
      refine tendsto_const_nhds.sub (h.congr fun n => ?_)
      simp only [Function.comp]; push_cast; congr 1; ring
    simpa only [sub_zero] using h2
  have ae1 : ∀ᵐ x ∂(volume.restrict I), x ∉ a '' (Finset.range (r + 1) : Set ℕ) :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (null_atoms r a))
  have ae2 : ∀ᵐ x ∂(volume.restrict I), slope r a w x ≠ c := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (C.null_level c)] with x hx hx' h
    exact hx ⟨hx', h⟩
  have lim : Filter.Tendsto (fun n => ∫ x in I, Complex.arg (F r a w (circleMap 0 (ρ n) x) - c * Complex.I))
      Filter.atTop (nhds (∫ x in I, (S.indicator (fun _ => π) x - π / 2))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => π) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · refine (Complex.measurable_arg.comp ?_).aestronglyMeasurable
      refine Measurable.sub_const ?_ _
      unfold F
      refine Finset.measurable_fun_sum _ fun j _ => Measurable.const_mul ?_ _
      have : Measurable (circleMap 0 (ρ n)) := (continuous_circleMap 0 (ρ n)).measurable
      exact (measurable_const.add this).div (measurable_const.sub this)
    · exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Complex.abs_arg_le_pi _
    · filter_upwards [ae1, ae2, ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3
      obtain ⟨k, hk, hxk⟩ : ∃ k < r, x ∈ Ioo (a k) (a (k + 1)) := by
        rcases C.cover h3 with h | h
        · exact absurd h h1
        · simp only [mem_iUnion, Finset.mem_range, exists_prop] at h; exact h
      have hs : ∀ j < r, sin ((x - a j) / 2) ≠ 0 := fun j hj => C.sin_ne hk hj hxk
      have hne : ∀ j < r, Complex.exp (a j * Complex.I) - Complex.exp (x * Complex.I) ≠ 0 := by
        intro j hj h
        have h5 := frac_circle (a j) x (hs j hj)
        have h7 : Complex.exp (x * Complex.I) = Complex.exp (a j * Complex.I) := (sub_eq_zero.1 h).symm
        rw [Complex.exp_eq_exp_iff_exists_int] at h7
        obtain ⟨n, hn⟩ := h7
        apply hs j hj
        have h8 : (x : ℂ) = a j + n * (2 * π) := by
          have := mul_right_cancel₀ Complex.I_ne_zero (show (x : ℂ) * Complex.I = (a j + n * (2 * π)) * Complex.I by
            rw [hn]; ring)
          exact this
        have h9 : x = a j + n * (2 * π) := by exact_mod_cast h8
        rw [show (x - a j) / 2 = n * π by rw [h9]; ring]
        exact sin_int_mul_pi n
      have t1 : Filter.Tendsto (fun n => circleMap 0 (ρ n) x) Filter.atTop (nhds (Complex.exp (x * Complex.I))) := by
        simp only [circleMap, zero_add]
        have := (Complex.continuous_ofReal.tendsto 1).comp ρt
        simpa using this.mul_const (Complex.exp (x * Complex.I))
      have t2 := ((F_diffAt (w := w) hne).continuousAt.tendsto.comp t1).sub_const ((c : ℂ) * Complex.I)
      rw [F_circle hs] at t2
      have e : Complex.I * (slope r a w x : ℂ) - c * Complex.I = ((slope r a w x - c : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [e] at t2
      have hsl : ((slope r a w x - c : ℝ) : ℂ) * Complex.I ∈ Complex.slitPlane := by
        right; simpa [sub_eq_zero] using h2
      have t3 := (Complex.continuousAt_arg hsl).tendsto.comp t2
      have lv : S.indicator (fun _ => π) x - π / 2 = Complex.arg (((slope r a w x - c : ℝ) : ℂ) * Complex.I) := by
        rcases lt_or_gt_of_ne h2 with h | h
        · rw [indicator_of_notMem (by simp [hS, h.le]), Eq.comm, zero_sub, ← neg_div, neg_div]
          exact Complex.arg_eq_neg_pi_div_two_iff.2 (by simp [h])
        · rw [indicator_of_mem (by simpa [hS] using h), Eq.comm, sub_half]
          exact Complex.arg_eq_pi_div_two_iff.2 (by simp [h])
      rw [lv]
      exact t3
  have const : ∀ n, ∫ x in I, Complex.arg (F r a w (circleMap 0 (ρ n) x) - c * Complex.I) = 2 * π * -arctan c := by
    intro n
    rw [← arg_one_sub, ← C.mean_arg c (ρ0 n) (ρ1 n), intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  have fin := tendsto_nhds_unique (lim.congr const) tendsto_const_nhds
  have hv : volume.real I = 2 * π := by rw [hI, measureReal_def]; simp [pi_pos.le]
  rw [integral_sub ((integrable_const _).indicator mS) (integrable_const _), integral_indicator mS,
    Measure.restrict_restrict mS, setIntegral_const, setIntegral_const, inter_comm] at fin
  simp only [smul_eq_mul, hv] at fin
  have : volume.real (I ∩ S) * π = (π - 2 * arctan c) * π := by linarith
  exact mul_right_cancel₀ pi_ne_zero this

/-- The set where minus the slope is above `c`. -/
def dn (r : ℕ) (a w : ℕ → ℝ) (c : ℝ) : Set ℝ := Ioo (a 0) (a 0 + 2 * π) ∩ {x | c < -slope r a w x}

lemma length_dn (C : Cfg r a w) (c : ℝ) : volume.real (dn r a w c) = π - 2 * arctan c := by
  have h1 := C.length_up (-c)
  have h2 := C.null_level (-c)
  have ms := measurable_slope r a w
  have m1 : MeasurableSet (up r a w (-c)) := measurableSet_Ioo.inter (measurableSet_lt measurable_const ms)
  have m2 : MeasurableSet (Ioo (a 0) (a 0 + 2 * π) ∩ {x | slope r a w x = -c}) :=
    measurableSet_Ioo.inter (measurableSet_eq_fun ms measurable_const)
  have fin : ∀ s ⊆ Ioo (a 0) (a 0 + 2 * π), volume s ≠ ⊤ := fun s hs =>
    ((measure_mono hs).trans_lt measure_Ioo_lt_top).ne
  have e : Ioo (a 0) (a 0 + 2 * π) = (up r a w (-c) ∪ (Ioo (a 0) (a 0 + 2 * π) ∩ {x | slope r a w x = -c})) ∪ dn r a w c := by
    ext x
    simp only [up, dn, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      rcases lt_trichotomy (-c) (slope r a w x) with h' | h' | h'
      · exact Or.inl (Or.inl ⟨h, h'⟩)
      · exact Or.inl (Or.inr ⟨h, h'.symm⟩)
      · exact Or.inr ⟨h, by linarith⟩
    · rintro ((h | h) | h) <;> exact h.1
  have d1 : Disjoint (up r a w (-c)) (Ioo (a 0) (a 0 + 2 * π) ∩ {x | slope r a w x = -c}) := by
    rw [Set.disjoint_left]; rintro x ⟨_, h⟩ ⟨_, h'⟩
    simp only [mem_ofPred_eq] at h h'; linarith
  have d2 : Disjoint (up r a w (-c) ∪ (Ioo (a 0) (a 0 + 2 * π) ∩ {x | slope r a w x = -c})) (dn r a w c) := by
    rw [Set.disjoint_left]; rintro x (⟨_, h⟩ | ⟨_, h⟩) ⟨_, h'⟩ <;> simp only [mem_ofPred_eq] at h h' <;> linarith
  have m3 : MeasurableSet (dn r a w c) := measurableSet_Ioo.inter (measurableSet_lt measurable_const ms.neg)
  have hv : volume.real (Ioo (a 0) (a 0 + 2 * π)) = 2 * π := by rw [measureReal_def]; simp [pi_pos.le]
  have s1 := congrArg volume.real e
  rw [measureReal_union d2 m3 (fin _ (union_subset inter_subset_left inter_subset_left)) (fin _ inter_subset_left),
    measureReal_union d1 m2 (fin _ inter_subset_left) (fin _ inter_subset_left), hv, h1, arctan_neg,
    measureReal_def volume (_ ∩ {x | slope r a w x = -c}), h2] at s1
  simp only [ENNReal.toReal_zero] at s1
  linarith

/-- Cauchy–Schwarz over the arcs. -/
lemma cauchy (C : Cfg r a w) {E : Set ℝ} (hE : E ⊆ Ioo (a 0) (a 0 + 2 * π)) :
    ENNReal.ofReal (volume.real E ^ 2) ≤ r * ∑ k ∈ Finset.range r, volume (Ioo (a k) (a (k + 1)) ∩ E) ^ 2 := by
  have fin : ∀ k, volume (Ioo (a k) (a (k + 1)) ∩ E) ≠ ⊤ := fun k =>
    ((measure_mono inter_subset_left).trans_lt (by simp)).ne
  have h1 : volume E ≤ ∑ k ∈ Finset.range r, volume (Ioo (a k) (a (k + 1)) ∩ E) := by
    calc volume E ≤ volume ((a '' (Finset.range (r + 1) : Set ℕ)) ∪ ⋃ k ∈ Finset.range r, (Ioo (a k) (a (k + 1)) ∩ E)) := by
          refine measure_mono fun x hx => ?_
          rcases C.cover (hE hx) with h | h
          · exact Or.inl h
          · right; simp only [mem_iUnion] at h ⊢
            obtain ⟨k, hk, hk'⟩ := h
            exact ⟨k, hk, hk', hx⟩
      _ ≤ 0 + volume (⋃ k ∈ Finset.range r, (Ioo (a k) (a (k + 1)) ∩ E)) :=
          (measure_union_le _ _).trans (by rw [null_atoms])
      _ ≤ _ := by rw [zero_add]; exact measure_biUnion_finset_le _ _
  have h2 : volume.real E ≤ ∑ k ∈ Finset.range r, volume.real (Ioo (a k) (a (k + 1)) ∩ E) := by
    have := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun k _ => fin k) h1
    rwa [ENNReal.toReal_sum fun k _ => fin k] at this
  have h3 : volume.real E ^ 2 ≤ r * ∑ k ∈ Finset.range r, volume.real (Ioo (a k) (a (k + 1)) ∩ E) ^ 2 := by
    refine (pow_le_pow_left₀ measureReal_nonneg h2 2).trans ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range r) (f := fun k => volume.real (Ioo (a k) (a (k + 1)) ∩ E))
  refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg r), ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_pow measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal (fin k)]

end Cfg

/-! ### The constant -/

lemma ct_bound {s : ℝ} (h0 : 0 < s) (h1 : s < π) : 0 < ct (s / 2) ∧ 2 * s * ct (s / 2) ≤ 4 := by
  have hs : 0 < sin (s / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos (s / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨div_pos hc hs, ?_⟩
  have := lt_tan (x := s / 2) (by linarith) (by linarith)
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
  rw [ct, ← mul_div_assoc, div_le_iff₀ hs]
  nlinarith

lemma int_cot : IntervalIntegrable (fun s => 2 * s * ct (s / 2)) volume 0 π ∧
    ∫ s in (0:ℝ)..π, 2 * s * ct (s / 2) = 4 * π * log 2 := by
  have i1 : IntervalIntegrable (fun s => 2 * s * ct (s / 2)) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le]
    refine Measure.integrableOn_of_bounded (M := 4) (by simp) ?_ ?_
    · have : Measurable fun s : ℝ => 2 * s * ct (s / 2) := by
        exact (measurable_const.mul measurable_id).mul (measurable_ct.comp (measurable_id.div_const 2))
      exact this.aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs => ?_)
      have := ct_bound hs.1 hs.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hs.1]) this.1.le)]
      exact this.2
  have i2 : IntervalIntegrable (fun s => log (sin (s / 2))) volume 0 π := by
    have := (intervalIntegrable_log_sin (a := 0) (b := π / 2)).comp_mul_left (c := 1 / 2)
    simpa [Function.comp_def, div_eq_inv_mul] using this
  refine ⟨i1, ?_⟩
  have v2 : ∫ s in (0:ℝ)..π, log (sin (s / 2)) = -π * log 2 := by
    rw [intervalIntegral.integral_comp_div (f := fun y => log (sin y)) two_ne_zero, zero_div,
      integral_log_sin_zero_pi_div_two, smul_eq_mul]
    ring
  have hd : ∀ s ∈ Ioo 0 π, HasDerivAt (fun s => 4 * s * log (sin (s / 2))) (4 * log (sin (s / 2)) + 2 * s * ct (s / 2)) s := by
    intro s hs
    have h : 0 < sin (s / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2, hs.1])
    have d1 : HasDerivAt (fun s : ℝ => sin (s / 2)) (cos (s / 2) * (1 / 2)) s :=
      ((hasDerivAt_id s).div_const 2).sin
    have d2 := ((hasDerivAt_id s).const_mul 4).mul (d1.log h.ne')
    refine d2.congr_deriv ?_
    simp only [ct, id]; field_simp; ring
  have l0 : Filter.Tendsto (fun s => 4 * s * log (sin (s / 2))) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have c1 : Continuous fun s : ℝ => 4 * (s * log s) - 4 * s * log π := by
      have := Real.continuous_mul_log
      fun_prop
    have t1 : Filter.Tendsto (fun s : ℝ => 4 * (s * log s) - 4 * s * log π) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have := (c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT pi_pos] with s hs
      have h : s / π ≤ sin (s / 2) := by
        have := mul_le_sin (x := s / 2) (by linarith [hs.1]) (by linarith [hs.2])
        calc s / π = 2 / π * (s / 2) := by ring
          _ ≤ _ := this
      have h2 := log_le_log (div_pos hs.1 pi_pos) h
      rw [log_div hs.1.ne' pi_ne_zero] at h2
      nlinarith [hs.1]
    · filter_upwards [Ioo_mem_nhdsGT pi_pos] with s hs
      have h : 0 < sin (s / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2, hs.1])
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.1]) (log_nonpos h.le (sin_le_one _))
  have l1 : Filter.Tendsto (fun s => 4 * s * log (sin (s / 2))) (nhdsWithin π (Iio π)) (nhds 0) := by
    have : ContinuousAt (fun s => 4 * s * log (sin (s / 2))) π := by
      refine ContinuousAt.mul (by fun_prop) (ContinuousAt.log (by fun_prop) (by simp))
    have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio π))
    simpa using h
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto pi_pos hd ((i2.const_mul 4).add i1) l0 l1
  rw [intervalIntegral.integral_add (i2.const_mul 4) i1, intervalIntegral.integral_const_mul, v2] at this
  linarith

lemma constant_le : ENNReal.ofReal (4 * π * log 2) ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((π - 2 * arctan t) ^ 2) := by
  have h1 : ENNReal.ofReal (4 * π * log 2) = ∫⁻ s in Ioo 0 π, ENNReal.ofReal (ct (s / 2)) * ENNReal.ofReal (2 * s) := by
    rw [← int_cot.2, intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      rw [← ENNReal.ofReal_mul (ct_bound hs.1 hs.2).1.le, mul_comm]
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).1 int_cot.1
    · exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs =>
        mul_nonneg (by linarith [hs.1]) (ct_bound hs.1 hs.2).1.le)
  rw [h1, cake (g := fun s => ct (s / 2)) (measurable_ct.comp (measurable_id.div_const 2)) (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (2 * s))]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ => ?_
  have hL : 0 ≤ π - 2 * arctan t := by linarith [arctan_lt_pi_div_two t]
  calc _ ≤ ∫⁻ s in Ioo 0 (π - 2 * arctan t), ENNReal.ofReal (2 * s) := by
        refine lintegral_mono_set ?_
        rintro s ⟨hs, hs'⟩
        refine ⟨hs.1, ?_⟩
        simp only [mem_ofPred_eq] at hs'
        have : ct (s / 2) = tan (π / 2 - s / 2) := by rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div, ct]
        rw [this] at hs'
        have h2 := arctan_strictMono hs'
        rw [arctan_tan (by linarith [hs.2, pi_pos]) (by linarith [hs.1])] at h2
        linarith
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL]
        · rw [intervalIntegral.integral_const_mul, integral_id]; congr 1; ring
        · exact ((by fun_prop : Continuous fun s : ℝ => 2 * s).integrableOn_Icc).mono_set Ioo_subset_Icc_self
        · exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs => by
            simp only [Pi.zero_apply]; linarith [hs.1])

/-! ### The main inequality for points with weights -/

lemma norm_sub (x a : ℝ) : ‖Complex.exp (x * Complex.I) - Complex.exp (a * Complex.I)‖ = |2 * sin ((x - a) / 2)| := by
  have : Complex.exp (x * Complex.I) - Complex.exp (a * Complex.I)
      = Complex.exp (a * Complex.I) * (Complex.exp (Complex.I * ((x - a : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [this, norm_mul, norm_e, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

/-- Twice the potential on the circle. -/
noncomputable def pot (r : ℕ) (a w : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range r, w j * (2 * log ‖Complex.exp (x * Complex.I) - Complex.exp (a j * Complex.I)‖)

namespace Cfg
variable {r : ℕ} {a w : ℕ → ℝ}

lemma pot_deriv {x : ℝ} (hx : ∀ j < r, sin ((x - a j) / 2) ≠ 0) : HasDerivAt (pot r a w) (slope r a w x) x := by
  have : pot r a w = fun x => ∑ j ∈ Finset.range r, w j * (2 * log (2 * sin ((x - a j) / 2))) := by
    ext x; simp only [pot, norm_sub, log_abs]
  rw [this]
  refine HasDerivAt.fun_sum fun j hj => HasDerivAt.const_mul _ ?_
  have h := hx j (Finset.mem_range.1 hj)
  have d1 : HasDerivAt (fun x : ℝ => sin ((x - a j) / 2)) (cos ((x - a j) / 2) * (1 / 2)) x :=
    (((hasDerivAt_id x).sub_const (a j)).div_const 2).sin
  have d2 := ((d1.const_mul 2).log (mul_ne_zero two_ne_zero h)).const_mul 2
  convert d2 using 1
  simp only [ct]; field_simp

lemma pot_integral (r : ℕ) (a w : ℕ → ℝ) : IntervalIntegrable (pot r a w) volume (a 0) (a 0 + 2 * π) ∧
    ∫ x in a 0..a 0 + 2 * π, pot r a w x = 0 := by
  have h : ∀ j, IntervalIntegrable (fun x : ℝ => log ‖Complex.exp (x * Complex.I) - Complex.exp (a j * Complex.I)‖) volume (a 0) (a 0 + 2 * π)
      ∧ ∫ x in a 0..a 0 + 2 * π, log ‖Complex.exp (x * Complex.I) - Complex.exp (a j * Complex.I)‖ = 0 := by
    intro j
    have per : Function.Periodic (fun x : ℝ => log ‖Complex.exp (x * Complex.I) - Complex.exp (a j * Complex.I)‖) (2 * π) := by
      intro x
      have := periodic_circleMap 0 1 x
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul] at this
      simp only [this]
    have i := circleIntegrable_log_norm_sub_const (a := Complex.exp (a j * Complex.I)) (c := 0) 1
    have v := circleAverage_log_norm_sub_const_of_mem_closedBall (a := Complex.exp (a j * Complex.I)) (c := 0) (R := 1)
      (by simp)
    simp only [CircleIntegrable, circleMap, zero_add, Complex.ofReal_one, one_mul] at i
    simp only [Real.circleAverage_def, circleMap, zero_add, Complex.ofReal_one, one_mul, log_one, smul_eq_mul,
      mul_eq_zero, inv_eq_zero] at v
    refine ⟨per.intervalIntegrable (by positivity) (t := 0) (by simpa using i) _ _, ?_⟩
    rw [per.intervalIntegral_add_eq (a 0) 0, zero_add]
    exact v.resolve_left (by simp [pi_ne_zero])
  unfold pot
  constructor
  · have e : (fun x : ℝ => ∑ j ∈ Finset.range r, w j * (2 * log ‖Complex.exp (x * Complex.I) - Complex.exp (a j * Complex.I)‖))
        = ∑ j ∈ Finset.range r, fun x : ℝ => w j * (2 * log ‖Complex.exp (x * Complex.I) - Complex.exp (a j * Complex.I)‖) := by
      ext x; simp
    rw [e]
    exact IntervalIntegrable.sum (Finset.range r) fun j _ => ((h j).1.const_mul 2).const_mul (w j)
  · rw [intervalIntegral.integral_finsetSum fun j _ => ((h j).1.const_mul 2).const_mul (w j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, (h j).2]; simp

/-- **The mean of the maxima of the arcs, weighted with the lengths of the arcs** (Theorem 2 of the page). `m k` is any upper bound
of the potential on the arc number `k`, for example the maximum. -/
theorem mean (C : Cfg r a w) {m : ℕ → ℝ} (hM : ∀ k < r, ∀ x ∈ Ioo (a k) (a (k + 1)), pot r a w x ≤ 2 * m k) :
    2 * π * (log 2 / r) ≤ ∑ k ∈ Finset.range r, (a (k + 1) - a k) * m k := by
  have hle : a 0 ≤ a 0 + 2 * π := by linarith [pi_pos]
  have ms := measurable_slope r a w
  have rpos : (0:ℝ) < r := by exact_mod_cast C.pos
  have ii : ∀ k < r, IntervalIntegrable (pot r a w) volume (a k) (a (k + 1)) := fun k hk => by
    refine (pot_integral r a w).1.mono_set ?_
    rw [uIcc_of_le (C.lt k hk).le, uIcc_of_le hle, ← C.last]
    exact Icc_subset_Icc (C.mono (Nat.zero_le _) hk.le) (C.mono hk le_rfl)
  -- the integral of `2 m - pot` over all arcs
  have nn : ∀ k < r, 0 ≤ ∫ x in a k..a (k + 1), (2 * m k - pot r a w x) := fun k hk => by
    rw [intervalIntegral.integral_of_le (C.lt k hk).le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx => sub_nonneg.2 (hM k hk x hx)
  have tot : ∑ k ∈ Finset.range r, ∫⁻ x in Ioo (a k) (a (k + 1)), ENNReal.ofReal (2 * m k - pot r a w x)
      = ENNReal.ofReal (2 * ∑ k ∈ Finset.range r, (a (k + 1) - a k) * m k) := by
    have e1 : ∀ k ∈ Finset.range r, ∫⁻ x in Ioo (a k) (a (k + 1)), ENNReal.ofReal (2 * m k - pot r a w x)
        = ENNReal.ofReal (∫ x in a k..a (k + 1), (2 * m k - pot r a w x)) := fun k hk => by
      rw [Finset.mem_range] at hk
      rw [intervalIntegral.integral_of_le (C.lt k hk).le, integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal]
      · exact (integrable_const _).sub ((intervalIntegrable_iff_integrableOn_Ioo_of_le (C.lt k hk).le).1 (ii k hk))
      · exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun x hx => sub_nonneg.2 (hM k hk x hx))
    rw [Finset.sum_congr rfl e1, ← ENNReal.ofReal_sum_of_nonneg fun k hk => nn k (Finset.mem_range.1 hk)]
    congr 1
    have e2 : ∀ k ∈ Finset.range r, ∫ x in a k..a (k + 1), (2 * m k - pot r a w x)
        = 2 * ((a (k + 1) - a k) * m k) - ∫ x in a k..a (k + 1), pot r a w x := fun k hk => by
      rw [intervalIntegral.integral_sub (by simp) (ii k (Finset.mem_range.1 hk)), intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, ← Finset.mul_sum,
      intervalIntegral.sum_integral_adjacent_intervals fun k hk => ii k hk, C.last, (pot_integral r a w).2, sub_zero]
  -- each arc
  have arcs : ∀ k ∈ Finset.range r, ∫⁻ t in Ioi (0:ℝ), (volume (Ioo (a k) (a (k + 1)) ∩ up r a w t) ^ 2
      + volume (Ioo (a k) (a (k + 1)) ∩ dn r a w t) ^ 2) ≤ 2 * ∫⁻ x in Ioo (a k) (a (k + 1)), ENNReal.ofReal (2 * m k - pot r a w x) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have := arc (M := 2 * m k) ms (fun x hx => pot_deriv fun j hj => C.sin_ne hk hj hx) (C.continuousOn hk)
      (C.strictAntiOn hk).antitoneOn (hM k hk)
    refine le_trans (le_of_eq (lintegral_congr fun t => ?_)) this
    rw [up, dn, ← inter_assoc, ← inter_assoc, inter_eq_left.2 (C.sub_Ioo hk)]
  have meas : ∀ k, Measurable fun t : ℝ => volume (Ioo (a k) (a (k + 1)) ∩ up r a w t) ^ 2 + volume (Ioo (a k) (a (k + 1)) ∩ dn r a w t) ^ 2 := by
    intro k
    refine Measurable.add ?_ ?_
    · refine Measurable.pow_const (Antitone.measurable fun t t' h => measure_mono ?_) 2
      exact inter_subset_inter_right _ (inter_subset_inter_right _ fun s (hs : t' < _) => h.trans_lt hs)
    · refine Measurable.pow_const (Antitone.measurable fun t t' h => measure_mono ?_) 2
      exact inter_subset_inter_right _ (inter_subset_inter_right _ fun s (hs : t' < _) => h.trans_lt hs)
  have chain : 2 * ENNReal.ofReal (4 * π * log 2) ≤ r * (2 * ENNReal.ofReal (2 * ∑ k ∈ Finset.range r, (a (k + 1) - a k) * m k)) := by
    calc 2 * ENNReal.ofReal (4 * π * log 2)
        ≤ 2 * ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((π - 2 * arctan t) ^ 2) := by gcongr; exact constant_le
      _ = ∫⁻ t in Ioi (0:ℝ), 2 * ENNReal.ofReal ((π - 2 * arctan t) ^ 2) := (lintegral_const_mul' _ _ (by simp)).symm
      _ ≤ ∫⁻ t in Ioi (0:ℝ), r * ∑ k ∈ Finset.range r, (volume (Ioo (a k) (a (k + 1)) ∩ up r a w t) ^ 2
            + volume (Ioo (a k) (a (k + 1)) ∩ dn r a w t) ^ 2) := by
          refine lintegral_mono fun t => ?_
          rw [Finset.sum_add_distrib, mul_add, two_mul]
          refine add_le_add ?_ ?_
          · rw [← C.length_up t]; exact C.cauchy inter_subset_left
          · rw [← C.length_dn t]; exact C.cauchy inter_subset_left
      _ = r * ∑ k ∈ Finset.range r, ∫⁻ t in Ioi (0:ℝ), (volume (Ioo (a k) (a (k + 1)) ∩ up r a w t) ^ 2
            + volume (Ioo (a k) (a (k + 1)) ∩ dn r a w t) ^ 2) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum _ fun k _ => meas k]
      _ ≤ r * ∑ k ∈ Finset.range r, 2 * ∫⁻ x in Ioo (a k) (a (k + 1)), ENNReal.ofReal (2 * m k - pot r a w x) := by
          gcongr with k hk; exact arcs k hk
      _ = _ := by rw [← Finset.mul_sum, tot]
  have l2 : 0 < log 2 := log_pos (by norm_num)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul rpos.le] at chain
  rcases (ENNReal.ofReal_le_ofReal_iff'.1 chain) with h | h
  · rw [← mul_div_assoc, div_le_iff₀ rpos]
    linarith
  · exact absurd h (not_le.2 (by positivity))

/-- One of the maxima is at least `log 2 / r`. -/
theorem main (C : Cfg r a w) {M : ℝ} (hM : ∀ x, (∀ j < r, sin ((x - a j) / 2) ≠ 0) → pot r a w x ≤ 2 * M) :
    log 2 / r ≤ M := by
  have h := C.mean (m := fun _ => M) fun k hk x hx => hM x fun j hj => C.sin_ne hk hj hx
  rw [← Finset.sum_mul, Finset.sum_range_sub, C.last, add_sub_cancel_left] at h
  exact le_of_mul_le_mul_left h (by positivity)

end Cfg

/-! ### Points on the circle, and polynomials -/

/-- **Conjecture 1″ of Konyagin and Lev** for different points: positive weights with sum 1 at the points of a finite set `S` of the
unit circle. Some point of the circle has a weighted product of distances of at least `2 ^ (1 / |S|)`. -/
theorem weighted (S : Finset ℂ) (hS : S.Nonempty) (h1 : ∀ s ∈ S, ‖s‖ = 1) (W : ℂ → ℝ) (hW : ∀ s ∈ S, 0 < W s)
    (hsum : ∑ s ∈ S, W s = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (2:ℝ) ^ ((1:ℝ) / S.card) ≤ ∏ s ∈ S, ‖z - s‖ ^ W s := by
  classical
  -- the angles in increasing order
  set T : Finset ℝ := S.image Complex.arg with hT
  have exparg : ∀ s ∈ S, Complex.exp (Complex.arg s * Complex.I) = s := fun s hs => by
    have := Complex.norm_mul_exp_arg_mul_I s
    rwa [h1 s hs, Complex.ofReal_one, one_mul] at this
  have inj : Set.InjOn Complex.arg S := fun s hs t ht h => by rw [← exparg s hs, ← exparg t ht, h]
  have hc : T.card = S.card := Finset.card_image_of_injOn inj
  set r := S.card with hr
  have rpos : 0 < r := hS.card_pos
  let e : Fin r ↪o ℝ := T.orderEmbOfFin hc
  let a : ℕ → ℝ := fun k => if h : k < r then e ⟨k, h⟩ else e ⟨0, rpos⟩ + 2 * π
  let w : ℕ → ℝ := fun k => W (Complex.exp (a k * Complex.I))
  have ak : ∀ k (h : k < r), a k = e ⟨k, h⟩ := fun k h => by simp [a, h]
  have mem : ∀ i : Fin r, ∃ s ∈ S, Complex.arg s = e i := fun i => by
    obtain ⟨s, hs, h⟩ := Finset.mem_image.1 (T.orderEmbOfFin_mem hc i)
    exact ⟨s, hs, h⟩
  have sumeq : ∀ f : ℂ → ℝ, ∑ j ∈ Finset.range r, f (Complex.exp (a j * Complex.I)) = ∑ s ∈ S, f s := by
    intro f
    have e1 : ∑ s ∈ S, f s = ∑ t ∈ T, f (Complex.exp (t * Complex.I)) := by
      rw [hT, Finset.sum_image inj]
      exact Finset.sum_congr rfl fun s hs => by rw [exparg s hs]
    have e2 : T = Finset.univ.map e.toEmbedding := (T.map_orderEmbOfFin_univ hc).symm
    rw [e1, e2, Finset.sum_map, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [ak i i.2]; rfl
  have memS : ∀ j < r, Complex.exp (a j * Complex.I) ∈ S := fun j hj => by
    obtain ⟨s, hs, h⟩ := mem ⟨j, hj⟩
    rw [ak j hj, ← h, exparg s hs]; exact hs
  have C : Cfg r a w := by
    refine ⟨rpos, fun k hk => ?_, by simp [a, rpos], fun j hj => hW _ (memS j hj), by rw [← hsum]; exact sumeq W⟩
    by_cases h : k + 1 < r
    · rw [ak k hk, ak _ h]
      exact e.strictMono (by simp [Fin.lt_def])
    · have h2 : a (k + 1) = e ⟨0, rpos⟩ + 2 * π := by simp [a, h]
      rw [ak k hk, h2]
      obtain ⟨s, _, h3⟩ := mem ⟨k, hk⟩
      obtain ⟨t, _, h4⟩ := mem ⟨0, rpos⟩
      rw [← h3, ← h4]
      linarith [Complex.arg_le_pi s, Complex.neg_pi_lt_arg t]
  -- the largest value on the circle
  have cont : Continuous fun z : ℂ => ∏ s ∈ S, ‖z - s‖ ^ W s :=
    continuous_finsetProd _ fun s hs => (by fun_prop : Continuous fun z : ℂ => ‖z - s‖).rpow_const fun _ => Or.inr (hW s hs).le
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn ⟨1, by simp⟩ cont.continuousOn
  set V := ∏ s ∈ S, ‖z - s‖ ^ W s with hV
  refine ⟨z, by simpa using hz, ?_⟩
  have pt : ∀ x : ℝ, (∀ j < r, sin ((x - a j) / 2) ≠ 0) → 0 < V ∧ pot r a w x ≤ 2 * log V := by
    intro x hx
    have ne : ∀ s ∈ S, 0 < ‖Complex.exp (x * Complex.I) - s‖ := fun s hs => by
      have : s ∈ T.image fun t : ℝ => Complex.exp (t * Complex.I) := by
        rw [hT, Finset.mem_image]; exact ⟨_, Finset.mem_image_of_mem _ hs, exparg s hs⟩
      rw [Finset.mem_image] at this
      obtain ⟨t, ht, rfl⟩ := this
      rw [← T.map_orderEmbOfFin_univ hc, Finset.mem_map] at ht
      obtain ⟨i, _, rfl⟩ := ht
      have h5 := hx i i.2
      rw [ak i i.2] at h5
      rw [norm_sub]
      exact abs_pos.2 (mul_ne_zero two_ne_zero h5)
    have h6 : 0 < ∏ s ∈ S, ‖Complex.exp (x * Complex.I) - s‖ ^ W s := Finset.prod_pos fun s hs => rpow_pos_of_pos (ne s hs) _
    have h7 : ∏ s ∈ S, ‖Complex.exp (x * Complex.I) - s‖ ^ W s ≤ V := hmax (by simp)
    refine ⟨h6.trans_le h7, ?_⟩
    have h8 := log_le_log h6 h7
    rw [log_prod fun s hs => (rpow_pos_of_pos (ne s hs) _).ne'] at h8
    have h9 : pot r a w x = 2 * ∑ s ∈ S, log (‖Complex.exp (x * Complex.I) - s‖ ^ W s) := by
      rw [← sumeq fun s => log (‖Complex.exp (x * Complex.I) - s‖ ^ W s), pot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [log_rpow (ne _ (memS j (Finset.mem_range.1 hj)))]
      ring
    linarith
  have Vpos : 0 < V := by
    have hk := C.lt 0 rpos
    exact (pt ((a 0 + a 1) / 2) fun j hj => C.sin_ne rpos hj ⟨by linarith, by simp only [zero_add] at *; linarith⟩).1
  have := C.main (M := log V) fun x hx => (pt x hx).2
  rw [← hV, rpow_def_of_pos two_pos, mul_one_div, ← le_log_iff_exp_le Vpos]
  exact this

open Polynomial in
/-- **Conjecture 1 of Konyagin and Lev (2002).** A complex polynomial of degree `n > 0` with exactly `r` distinct roots, leading
coefficient `a_n` and constant term `a_0` satisfies `|P z| ≥ √|a_0 a_n| · 2 ^ (n / r)` for some `z` on the unit circle. -/
theorem konyagin_lev (P : ℂ[X]) (hP : 0 < P.natDegree) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      √(‖P.coeff 0‖ * ‖P.leadingCoeff‖) * (2:ℝ) ^ ((P.natDegree : ℝ) / P.roots.toFinset.card) ≤ ‖P.eval z‖ := by
  classical
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  rcases eq_or_ne (P.coeff 0) 0 with h0 | h0
  · exact ⟨1, by simp, by simp [h0]⟩
  set n := P.natDegree with hn
  have npos : (0:ℝ) < n := by exact_mod_cast hP
  have card : P.roots.card = n := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have fac : P = C P.leadingCoeff * (P.roots.map fun s => X - C s).prod := (IsAlgClosed.splits P).eq_prod_roots
  have root0 : ∀ s ∈ P.roots, s ≠ 0 := by
    rintro s hs rfl
    exact h0 (by rw [coeff_zero_eq_eval_zero]; exact (mem_roots hP0).1 hs)
  let d : ℂ → ℂ := fun s => s / ‖s‖
  have d1 : ∀ s : ℂ, s ≠ 0 → ‖d s‖ = 1 := fun s hs => by simp [d, hs]
  let S : Finset ℂ := (P.roots.map d).toFinset
  let W : ℂ → ℝ := fun s => ((P.roots.map d).count s : ℝ) / n
  have hS : S.Nonempty := by
    obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [card]; exact hP)
    exact ⟨d s, by simpa [S] using ⟨s, by simpa using hs, rfl⟩⟩
  have hS1 : ∀ s ∈ S, ‖s‖ = 1 := by
    intro s hs
    rw [Multiset.mem_toFinset, Multiset.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact d1 t (root0 t ht)
  have hW : ∀ s ∈ S, 0 < W s := fun s hs =>
    div_pos (by exact_mod_cast Multiset.count_pos.2 (Multiset.mem_toFinset.1 hs)) npos
  have hsum : ∑ s ∈ S, W s = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq, Multiset.card_map, card, div_self npos.ne']
  obtain ⟨z, hz, hle⟩ := weighted S hS hS1 W hW hsum
  refine ⟨z, hz, ?_⟩
  -- fewer directions than roots
  have hcard : S.card ≤ P.roots.toFinset.card := by
    have : S = P.roots.toFinset.image d := by ext; simp [S]
    rw [this]; exact Finset.card_image_le
  have cpos : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have b1 : (2:ℝ) ^ ((n:ℝ) / P.roots.toFinset.card) ≤ (P.roots.map fun s => ‖z - d s‖).prod := by
    have e1 : (P.roots.map fun s => ‖z - d s‖).prod = (∏ s ∈ S, ‖z - s‖ ^ W s) ^ (n:ℝ) := by
      rw [← Real.finsetProd_rpow _ _ fun s _ => by positivity]
      rw [show (P.roots.map fun s => ‖z - d s‖) = (P.roots.map d).map fun s => ‖z - s‖ by rw [Multiset.map_map]; rfl,
        Finset.prod_multiset_map_count]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [← rpow_mul (norm_nonneg _), div_mul_cancel₀ _ npos.ne', rpow_natCast]
    rw [e1]
    calc (2:ℝ) ^ ((n:ℝ) / P.roots.toFinset.card) ≤ (2:ℝ) ^ ((1:ℝ) / S.card * n) := by
          refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left npos.le cpos (by exact_mod_cast hcard)
      _ = ((2:ℝ) ^ ((1:ℝ) / S.card)) ^ (n:ℝ) := rpow_mul (by norm_num) _ _
      _ ≤ _ := rpow_le_rpow (by positivity) hle npos.le
  -- one root
  have one : ∀ s : ℂ, s ≠ 0 → √‖s‖ * ‖z - d s‖ ≤ ‖z - s‖ := by
    intro s hs
    have p : 0 < ‖s‖ := norm_pos_iff.2 hs
    rw [← abs_of_nonneg (norm_nonneg (z - s)), ← sqrt_sq_eq_abs, ← abs_of_nonneg (norm_nonneg (z - d s)), ← sqrt_sq_eq_abs,
      ← sqrt_mul p.le]
    apply sqrt_le_sqrt
    have hs' : s = (‖s‖ : ℂ) * d s := by simp only [d]; field_simp [show (‖s‖ : ℂ) ≠ 0 by exact_mod_cast p.ne']
    have hd := d1 s hs
    generalize d s = u at *
    generalize ‖s‖ = t at *
    subst hs'
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hz2 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num
    have hu2 : u.re * u.re + u.im * u.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hd]; norm_num
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    nlinarith [sq_nonneg (t - 1)]
  -- all roots
  have all : ∀ m : Multiset ℂ, (∀ s ∈ m, s ≠ 0) →
      √((m.map fun s => ‖s‖).prod) * (m.map fun s => ‖z - d s‖).prod ≤ (m.map fun s => ‖z - s‖).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons s m ih =>
      intro h
      have i1 := ih fun t ht => h t (Multiset.mem_cons_of_mem ht)
      have i2 := one s (h s (Multiset.mem_cons_self s m))
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [sqrt_mul (norm_nonneg s)]
      calc _ = (√‖s‖ * ‖z - d s‖) * (√((m.map fun s => ‖s‖).prod) * (m.map fun s => ‖z - d s‖).prod) := by ring
        _ ≤ _ := mul_le_mul i2 i1 (mul_nonneg (sqrt_nonneg _) (Multiset.prod_nonneg fun x hx => by
            obtain ⟨t, _, rfl⟩ := Multiset.mem_map.1 hx; exact norm_nonneg _)) (norm_nonneg _)
  have ev : ∀ y : ℂ, ‖P.eval y‖ = ‖P.leadingCoeff‖ * (P.roots.map fun s => ‖y - s‖).prod := by
    intro y
    conv_lhs => rw [fac]
    rw [eval_mul, eval_C, norm_mul, eval_multiset_prod, Multiset.map_map]
    congr 1
    have np : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map fun s => ‖s‖).prod := fun m => by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons s m ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]
    rw [np, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun s _ => by simp
  have c0 : ‖P.coeff 0‖ = ‖P.leadingCoeff‖ * (P.roots.map fun s => ‖s‖).prod := by
    rw [coeff_zero_eq_eval_zero, ev 0]; simp
  rw [c0, ev z, show ‖P.leadingCoeff‖ * (P.roots.map fun s => ‖s‖).prod * ‖P.leadingCoeff‖
    = ‖P.leadingCoeff‖ ^ 2 * (P.roots.map fun s => ‖s‖).prod by ring, sqrt_mul (by positivity), sqrt_sq (norm_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left b1 (sqrt_nonneg _)).trans (all _ root0)

open Polynomial in
/-- The bound is reached by `(X ^ r - 1) ^ m`. -/
theorem sharp {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    ((X ^ r - 1 : ℂ[X]) ^ m).natDegree = r * m ∧ ((X ^ r - 1 : ℂ[X]) ^ m).roots.toFinset.card = r ∧
    ‖((X ^ r - 1 : ℂ[X]) ^ m).coeff 0‖ = 1 ∧ ((X ^ r - 1 : ℂ[X]) ^ m).leadingCoeff = 1 ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖((X ^ r - 1 : ℂ[X]) ^ m).eval z‖ ≤ (2:ℝ) ^ (((r * m : ℕ) : ℝ) / r) := by
  classical
  have mon : (X ^ r - 1 : ℂ[X]).Monic := monic_X_pow_sub_C 1 hr.ne'
  have deg : (X ^ r - 1 : ℂ[X]).natDegree = r := natDegree_X_pow_sub_C (r := (1:ℂ))
  refine ⟨by rw [mon.natDegree_pow, deg, mul_comm], ?_, ?_, mon.pow m, fun z hz => ?_⟩
  · have h1 : ((X ^ r - 1 : ℂ[X]) ^ m).roots.toFinset = nthRootsFinset r (1:ℂ) := by
      ext z
      rw [Multiset.mem_toFinset, roots_pow, Multiset.mem_nsmul, mem_nthRootsFinset hr, mem_roots mon.ne_zero]
      simp [hm.ne', sub_eq_zero]
    rw [h1]
    exact (Complex.isPrimitiveRoot_exp r hr.ne').card_nthRootsFinset
  · rw [coeff_zero_eq_eval_zero]; simp [hr.ne']
  · have e : ((r * m : ℕ) : ℝ) / r = m := by
      have : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      push_cast; field_simp
    rw [e, rpow_natCast, eval_pow, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
    calc ‖(X ^ r - 1 : ℂ[X]).eval z‖ = ‖z ^ r - 1‖ := by simp
      _ ≤ ‖z ^ r‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz]; norm_num

end FewRoots

#print axioms FewRoots.Cfg.mean
#print axioms FewRoots.weighted
#print axioms FewRoots.konyagin_lev
#print axioms FewRoots.sharp
