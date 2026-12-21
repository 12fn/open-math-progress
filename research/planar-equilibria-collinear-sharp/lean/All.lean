import Sharpness

/-! Arbitrary labels and line orientation. -/
noncomputable section
open Set Filter Topology
namespace Sharp
variable {n : ℕ} {p : Params n ℂ}

/-- Rotation by a unit complex number puts the sites on the real axis. -/
def ThroughOrigin (p : Params n ℂ) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, (u * p.1 i).im = 0

def relabel (u : ℂ) (e : Equiv.Perm (Fin n)) (p : Params n ℂ) : Params n ℂ :=
  (fun i => u * p.1 (e i), fun i => p.2 (e i))

lemma relabel_count (p : Params n ℂ) (e : Equiv.Perm (Fin n)) {u : ℂ} (hu : ‖u‖ = 1) :
    (physical (relabel u e p)).encard = (physical p).encard := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have inj : Function.Injective (fun z => u * z) := fun _ _ h => mul_left_cancel₀ hn h
  have eq : physical (relabel u e p) = (fun z => u * z) '' physical p := by
    ext x
    obtain ⟨z, rfl⟩ : ∃ z, u * z = x := ⟨x/u, mul_div_cancel₀ x hn⟩
    have he (i) : term (relabel u e p) (u*z) i = u * term p z (e i) := by
      dsimp [term, relabel]
      rw [← mul_sub, norm_mul, hu, one_mul, mul_left_comm]
    have hs : ∑ i, term (relabel u e p) (u*z) i = u * ∑ i, term p z i := by
      simp_rw [he]
      rw [← Finset.mul_sum, Equiv.sum_comp e (term p z)]
    constructor
    · rintro ⟨hx,hz⟩
      refine ⟨z, ⟨?_, inj (hz.trans hs)⟩, rfl⟩
      intro i hi
      obtain ⟨j,rfl⟩ := e.surjective i
      exact hx j (congrArg (u * ·) hi)
    · rintro ⟨w, hw, hwz⟩
      have hw' : w = z := inj hwz
      subst w
      exact ⟨fun i hi => hw.1 (e i) (inj hi), (congrArg (u * ·) hw.2).trans hs.symm⟩
  rw [eq, inj.encard_image]

lemma sorted (a : Fin n → ℝ) (ha : Function.Injective a) :
    ∃ e : Equiv.Perm (Fin n), StrictMono (fun i => a (e i)) := by
  let s := Finset.univ.image a
  have hs : s.card = n := by
    rw [show s = Finset.univ.image a from rfl, Finset.card_image_of_injective _ ha, Finset.card_fin]
  let f := s.orderEmbOfFin hs
  have h (i) : ∃ j, a j = f i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem s hs i)
    exact ⟨j,hj⟩
  choose g hg using h
  have hi : Function.Injective g := by
    intro i j he
    apply f.injective
    rw [← hg, ← hg, he]
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi)
  refine ⟨e, ?_⟩
  change StrictMono fun i => a (g i)
  simp_rw [hg]
  exact f.strictMono

/-- Full target for any orientation and labels, including a center at the origin. -/
theorem arbitrary_line (hn : 2 ≤ n) (hg : Good p) (hl : ThroughOrigin p) :
    ((physical p).encard = n + 1 ∨ (physical p).encard = n + 3) ∧
    ∃ U : Set (Params n ℂ), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, Good q ∧ (physical q).encard ≤ n + 3 := by
  obtain ⟨u,hu,h⟩ := hl
  have hnz : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  let a := fun i => (u * p.1 i).re
  have ha : Function.Injective a := by
    intro i j he
    exact hg.1 (mul_left_cancel₀ hnz (Complex.ext he ((h i).trans (h j).symm)))
  obtain ⟨e,he⟩ := sorted a ha
  let m := fun i => p.2 (e i)
  have hm : ∀ i, 0 < m i := fun i => hg.2 (e i)
  have eq : relabel u e p = lineParams (fun i => a (e i)) m := by
    refine Prod.ext ?_ rfl
    exact funext fun i => Complex.ext rfl (h (e i))
  constructor
  · rw [← relabel_count p e hu, eq, plane_count]
    exact (line_count he hm hn).imp_right And.left
  · obtain ⟨V, hv, hx, hb⟩ := uniform_bound he hm hn
    have hc : Continuous (relabel u e : Params n ℂ → Params n ℂ) := by
      unfold relabel
      fun_prop
    have hw : ∀ᶠ q in 𝓝 p, Good q ∧ (physical q).encard ≤ n + 3 := by
      filter_upwards [good_near hg, (hv.preimage hc).mem_nhds
        (show p ∈ relabel u e ⁻¹' V by rw [mem_preimage, eq]; exact hx)] with q hq hV
      rw [← relabel_count q e hu]
      exact ⟨hq,hb _ hV⟩
    obtain ⟨W, hw', ho, hp⟩ := mem_nhds_iff.mp hw
    exact ⟨W, ho, hp, fun _ hx => hw' hx⟩

#print axioms arbitrary_line
#print axioms open_sharpness
end Sharp
