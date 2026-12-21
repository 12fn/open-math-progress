import Mathlib

/-! The local upper bound. No symmetry is required of the nearby functions.
The derivative in Lean is totalized. Rolle's theorem still applies when the
derivative is undefined, since the corresponding value of deriv is zero. -/
open Set Filter Topology
noncomputable section
namespace Sharp

lemma four_points {S : Set ℝ} (h : 3 < S.encard) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a < b ∧ b < c ∧ c < d := by
  have h4 : ((4:ℕ):ℕ∞) ≤ S.encard := by
    simpa only [show (3:ℕ∞) + 1 = (↑(4:ℕ):ℕ∞) by norm_cast] using (ENat.add_one_le_iff (m := 3) (by simp)).mpr h
  obtain ⟨T, hT, hcard⟩ := exists_subset_encard_eq h4
  have hfin := finite_of_encard_eq_coe hcard
  have hc : hfin.toFinset.card = 4 :=
    ENat.natCast_inj.mp (hfin.encard_eq_coe_toFinset_card.symm.trans hcard)
  let e := hfin.toFinset.orderEmbOfFin hc
  have he (i) : e i ∈ S :=
    hT (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hc i))
  exact ⟨e 0, he _, e 1, he _, e 2, he _, e 3, he _,
    e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide)⟩

lemma between {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ} (hf : ContinuousOn f I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (h : a < b) (fa : f a = 0) (fb : f b = 0) :
    ∃ c ∈ I, deriv f c = 0 ∧ a < c ∧ c < b := by
  have sub := hI.out ha hb
  obtain ⟨c, hc, hz⟩ := exists_deriv_eq_zero h (hf.mono sub) (fa.trans fb.symm)
  exact ⟨c, sub (Ioo_subset_Icc_self hc), hz, hc⟩

theorem rolle_bound {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (h0 : ContinuousOn f I) (h1 : ContinuousOn (deriv f) I)
    (h2 : ContinuousOn (deriv (deriv f)) I)
    (h3 : ∀ x ∈ I, 0 < deriv (deriv (deriv f)) x) :
    {x ∈ I | f x = 0}.encard ≤ 3 := by
  by_contra! h
  obtain ⟨a, ⟨ha, fa⟩, b, ⟨hb, fb⟩, c, ⟨hc, fc⟩, d, ⟨hd, fd⟩, ab, bc, cd⟩ := four_points h
  obtain ⟨u, hu, fu, _, ub⟩ := between hI h0 ha hb ab fa fb
  obtain ⟨v, hv, fv, bv, vc⟩ := between hI h0 hb hc bc fb fc
  obtain ⟨w, hw, fw, cw, _⟩ := between hI h0 hc hd cd fc fd
  obtain ⟨r, hr, fr, _, rv⟩ := between hI h1 hu hv (ub.trans bv) fu fv
  obtain ⟨s, hs, fs, vs, _⟩ := between hI h1 hv hw (vc.trans cw) fv fw
  obtain ⟨t, ht, ft, _⟩ := between hI h2 hr hs (rv.trans vs) fr fs
  exact (h3 t ht).ne' ft

variable {P X : Type*} [TopologicalSpace P] {p₀ : P}

/-- The regular equation supplies a graph parametrization of the singular box.
Continuity and the positivity test at the base point suffice for the rest. -/
theorem graph_bound (h : P → ℝ → ℝ) (graph : P → ℝ → X)
    (hc : ∀ᶠ q : P × ℝ in 𝓝 (p₀, 0), ContinuousAt (h q.1) q.2 ∧
      ContinuousAt (deriv (h q.1)) q.2 ∧ ContinuousAt (deriv (deriv (h q.1))) q.2)
    (ht : ContinuousAt (fun q : P × ℝ => deriv (deriv (deriv (h q.1))) q.2) (p₀, 0))
    (hp : 0 < deriv (deriv (deriv (h p₀))) 0) :
    ∃ I ∈ 𝓝 (0:ℝ), ∀ᶠ p in 𝓝 p₀, (graph p '' {y ∈ I | h p y = 0}).encard ≤ 3 := by
  have hpos : ∀ᶠ q : P × ℝ in 𝓝 (p₀, 0), 0 < deriv (deriv (deriv (h q.1))) q.2 :=
    ht.eventually (lt_mem_nhds hp)
  obtain ⟨U, hu, V, hv, he⟩ := mem_nhds_prod_iff.mp (hc.and hpos)
  obtain ⟨l, r, hlr, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  refine ⟨Ioo l r, isOpen_Ioo.mem_nhds hlr, ?_⟩
  filter_upwards [hu] with p hpu
  have hh (y) (hy : y ∈ Ioo l r) := he (show (p,y) ∈ U ×ˢ V from ⟨hpu, hs hy⟩)
  apply (encard_image_le _ _).trans
  apply rolle_bound ordConnected_Ioo
  · exact fun y hy => (hh y hy).1.1.continuousWithinAt
  · exact fun y hy => (hh y hy).1.2.1.continuousWithinAt
  · exact fun y hy => (hh y hy).1.2.2.continuousWithinAt
  · exact fun y hy => (hh y hy).2

#print axioms graph_bound
end Sharp
