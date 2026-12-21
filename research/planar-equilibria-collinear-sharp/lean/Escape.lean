import Mathlib

/-! Uniform localization for arbitrary motions of all positions and masses.
At a pole we use a scalar identity continuous across that pole. -/
open Set Filter Topology
noncomputable section
namespace Sharp
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Params (n : ℕ) (E : Type*) := (Fin n → E) × (Fin n → ℝ)

def term (p : Params n E) (X : E) (i : Fin n) : E :=
  (p.2 i / ‖X - p.1 i‖^3) • (X - p.1 i)

def physical (p : Params n E) : Set E :=
  {X | (∀ i, X ≠ p.1 i) ∧ X = ∑ i, term p X i}

variable {p : Params n E} {X : E}

lemma term_norm (i : Fin n) (h : X ≠ p.1 i) :
    ‖term p X i‖ = |p.2 i| / ‖X - p.1 i‖^2 := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [term, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg
    (show 0 ≤ ‖X-p.1 i‖^3 by positivity)]
  field_simp

def radius (p : Params n E) := (1:ℝ) + ∑ i, (‖p.1 i‖ + |p.2 i|)

lemma bounded (h : X ∈ physical p) : ‖X‖ ≤ radius p := by
  by_contra! he
  unfold radius at he
  have hd (i) : 1 ≤ ‖X - p.1 i‖ := by
    have hle := Finset.single_le_sum (f := fun j => ‖p.1 j‖ + |p.2 j|)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    linarith [norm_sub_norm_le X (p.1 i), abs_nonneg (p.2 i)]
  have hb : ‖X‖ ≤ ∑ i, (‖p.1 i‖ + |p.2 i|) := by
    calc
      ‖X‖ = ‖∑ i, term p X i‖ := congrArg norm h.2
      _ ≤ ∑ i, ‖term p X i‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [term_norm i (h.1 i)]
        exact (div_le_self (abs_nonneg _) (by nlinarith [hd i])).trans
          (le_add_of_nonneg_left (norm_nonneg _))
  linarith

lemma term_sum_cont (s : Finset (Fin n)) (h : ∀ i ∈ s, X ≠ p.1 i) :
    ContinuousAt (fun z : Params n E × E => ∑ i ∈ s, term z.1 z.2 i) (p, X) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hne : ‖X - p.1 i‖^3 ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h i (by simp))))
    have ht : ContinuousAt (fun z : Params n E × E => term z.1 z.2 i) (p, X) := by
      unfold term
      fun_prop (disch := exact hne)
    exact ht.add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def residual (i : Fin n) (z : Params n E × E) : ℝ :=
  ‖z.2 - ∑ j ∈ Finset.univ.erase i, term z.1 z.2 j‖ * ‖z.2 - z.1.1 i‖^2 - |z.1.2 i|

lemma residual_zero (h : X ∈ physical p) (i : Fin n) : residual i (p,X) = 0 := by
  have he : X - ∑ j ∈ Finset.univ.erase i, term p X j = term p X i := by
    rw [sub_eq_iff_eq_add, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact h.2
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h.1 i))
  unfold residual
  dsimp only
  rw [he, term_norm i (h.1 i)]
  field_simp
  ring

lemma excludes (hc : Function.Injective p.1) (hm : ∀ i, 0 < p.2 i)
    (h : X ∉ physical p) :
    ∀ᶠ z : Params n E × E in 𝓝 (p, X), z.2 ∉ physical z.1 := by
  by_cases hne : ∀ i, X ≠ p.1 i
  · have hs := term_sum_cont Finset.univ (p := p) (X := X) (fun i _ => hne i)
    have hf : ContinuousAt (fun z : Params n E × E => z.2 - ∑ i, term z.1 z.2 i)
        (p, X) := continuousAt_snd.sub hs
    have hn : X - ∑ i, term p X i ≠ 0 :=
      sub_ne_zero.mpr fun e => h ⟨hne, e⟩
    filter_upwards [hf.eventually_ne hn] with z hz hg
    exact hz (sub_eq_zero.mpr hg.2)
  · push Not at hne
    obtain ⟨i, rfl⟩ := hne
    have hs := term_sum_cont (Finset.univ.erase i) (p := p) (X := p.1 i)
      (fun j hj => hc.ne (Finset.mem_erase.mp hj).1.symm)
    have hf : ContinuousAt (residual i) (p, p.1 i) := by
      unfold residual
      exact (((continuousAt_snd.sub hs).norm).mul (by fun_prop)).sub (by fun_prop)
    have hn : residual i (p, p.1 i) ≠ 0 := by simp [residual, (hm i).ne']
    filter_upwards [hf.eventually_ne hn] with z hz hg
    exact hz (residual_zero hg i)

theorem localization [ProperSpace E] (hc : Function.Injective p.1) (hm : ∀ i, 0 < p.2 i)
    {U : Set E} (hu : IsOpen U) (h : physical p ⊆ U) :
    ∀ᶠ q in 𝓝 p, physical q ⊆ U := by
  let R := radius p + 1
  let K := Metric.closedBall (0:E) R \ U
  let W := {z : Params n E × E | z.2 ∉ physical z.1}
  have hk : IsCompact K := (isCompact_closedBall _ _).diff hu
  have hw : ({p} : Set (Params n E)) ×ˢ K ⊆ interior W := by
    rintro ⟨q, X⟩ ⟨hq, _, hX⟩
    obtain rfl : q = p := hq
    exact mem_interior_iff_mem_nhds.mpr (excludes hc hm (fun hx => hX (h hx)))
  obtain ⟨A, B, ha, _, hpa, hkb, hab⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hw
  have hr : ContinuousAt radius p := by unfold radius; fun_prop
  have hh : ∀ᶠ q in 𝓝 p, radius q < R :=
    hr.eventually (gt_mem_nhds (show radius p < R by dsimp [R]; linarith))
  filter_upwards [ha.mem_nhds (hpa (mem_singleton p)), hh] with q hq hR X hX
  by_contra hx
  have hball : X ∈ Metric.closedBall (0:E) R := by
    simpa [Metric.mem_closedBall] using (bounded hX).trans hR.le
  exact (show X ∉ physical q from interior_subset
    (hab (show (q,X) ∈ A ×ˢ B from ⟨hq, hkb ⟨hball, hx⟩⟩))) hX

#print axioms localization
end Sharp
