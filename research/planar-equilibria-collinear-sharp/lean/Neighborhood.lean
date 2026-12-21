import Cubic
import Rolle
import Escape

/-! Assemble the global bound from local implicit-function data. Here ℂ
denotes the real Euclidean plane, with unrestricted nearby sites in ℂ. -/
open Set Filter Topology
noncomputable section
namespace Sharp
variable {n : ℕ} {a m : Fin n → ℝ}

def lineParams (a m : Fin n → ℝ) : Params n ℂ := (fun i => (a i : ℂ), m)

lemma real_plane (z : ℂ) :
    z ∈ physical (lineParams a m) ↔ Root a m z.re z.im := by
  have e (i) : Complex.normSq (z - (a i : ℂ)) = L a z.re z.im i := by
    simp [Complex.normSq_apply, L, pow_two]
  have hp (i) : 0 < L a z.re z.im i ↔ z ≠ (a i : ℂ) := by
    rw [← e, Complex.normSq_pos, sub_ne_zero]
  have hr (i) : (term (lineParams a m) z i).re = wt a m z.re z.im i * (z.re-a i) := by
    rw [term, Complex.smul_re]
    simp [Complex.norm_def, lineParams, wt, e]
  have hi (i) : (term (lineParams a m) z i).im = wt a m z.re z.im i * z.im := by
    rw [term, Complex.smul_im]
    simp [Complex.norm_def, lineParams, wt, e]
  constructor
  · rintro ⟨hne, h⟩
    rw [Complex.ext_iff, Complex.re_sum, Complex.im_sum] at h
    simp_rw [hr, hi, ← Finset.sum_mul] at h
    exact ⟨fun i => (hp i).mpr (hne i), h.1.symm, h.2.symm⟩
  · intro h
    refine ⟨fun i => (hp i).mp (h.pos i), ?_⟩
    rw [Complex.ext_iff, Complex.re_sum, Complex.im_sum]
    simp_rw [hr, hi, ← Finset.sum_mul]
    exact ⟨h.first.symm, h.second.symm⟩

lemma plane_count :
    (physical (lineParams a m)).encard = (roots a m).encard := by
  have he : Complex.equivRealProd '' physical (lineParams a m) = roots a m := by
    ext v
    obtain ⟨z, rfl⟩ := Complex.equivRealProd.surjective v
    rw [Complex.equivRealProd.injective.mem_set_image]
    exact real_plane z
  rw [← he, Complex.equivRealProd.injective.encard_image]

def LocalBound (p : Params n ℂ) (S : Set ℂ) (k : ℕ∞) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ S ⊆ U ∧ ∀ᶠ q in 𝓝 p, (physical q ∩ U).encard ≤ k

variable {p : Params n ℂ} {A B : Set ℂ} {j k : ℕ∞}

lemma LocalBound.union (u : LocalBound p A j) (v : LocalBound p B k) :
    LocalBound p (A ∪ B) (j+k) := by
  obtain ⟨U, ho, hu, h1⟩ := u
  obtain ⟨V, go, gv, h2⟩ := v
  refine ⟨U ∪ V, ho.union go, union_subset_union hu gv, ?_⟩
  filter_upwards [h1, h2] with q hq gq
  rw [inter_union_distrib_left]
  exact (encard_union_le _ _).trans (add_le_add hq gq)

lemma simple_union (hA : A.Finite) (h : ∀ z ∈ A, LocalBound p {z} 1) :
    LocalBound p A A.encard := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨∅, isOpen_empty, Subset.rfl, Eventually.of_forall fun _ => by simp⟩
  | @insert z S hz _ ih =>
    rw [encard_insert_of_notMem hz]
    have e := (ih fun x hx => h x (Or.inr hx)).union (h z (Or.inl rfl))
    simpa [union_comm] using e

lemma LocalBound.global (h : LocalBound p (physical p) k)
    (hc : Function.Injective p.1) (hm : ∀ i, 0 < p.2 i) :
    ∀ᶠ q in 𝓝 p, (physical q).encard ≤ k := by
  obtain ⟨U, hu, hU, hc'⟩ := h
  filter_upwards [localization hc hm hu hU, hc'] with q h1 h2
  rwa [inter_eq_self_of_subset_left h1] at h2

/-- Data supplied by the two implicit graphs at a singular root. -/
structure Chart (a m : Fin n → ℝ) (b : ℝ) where
  ξ : ℝ → ℝ
  start : ξ 0 = b
  diff : DifferentiableAt ℝ ξ 0
  first : ∀ᶠ u in 𝓝 0, ξ u = ∑ i, along a m ξ i u * (ξ u - a i)
  reg : Regular (Q a m ξ)
  h : Params n ℂ → ℝ → ℝ
  graph : Params n ℂ → ℝ → ℂ
  base : h (lineParams a m) =ᶠ[𝓝 0] fun y => y * Q a m ξ (y^2)
  smooth : ∀ᶠ q : Params n ℂ × ℝ in 𝓝 (lineParams a m, 0), ContinuousAt (h q.1) q.2 ∧
    ContinuousAt (deriv (h q.1)) q.2 ∧ ContinuousAt (deriv (deriv (h q.1))) q.2
  third : ContinuousAt (fun q : Params n ℂ × ℝ => deriv (deriv (deriv (h q.1))) q.2)
    (lineParams a m, 0)
  cover : ∀ I ∈ 𝓝 (0:ℝ), ∃ U ∈ 𝓝 (b : ℂ), ∀ᶠ p in 𝓝 (lineParams a m),
    physical p ∩ U ⊆ graph p '' {y ∈ I | h p y = 0}

lemma chart_bound (ha : StrictMono a) (hm : ∀ i, 0 < m i) (hn : 2 ≤ n)
    {b : ℝ} (hb : Special a m b 0) (C : Chart a m b) :
    LocalBound (lineParams a m) {(b:ℂ)} 3 := by
  have h0 : Special a m (C.ξ 0) 0 := C.start.symm ▸ hb
  have hp := cubic ha hm hn h0 C.diff.hasDerivAt C.first C.reg
  rw [← C.base.deriv.deriv.deriv_eq] at hp
  obtain ⟨I, hi, he⟩ := graph_bound C.h C.graph C.smooth C.third hp
  obtain ⟨U, hu, hc⟩ := C.cover I hi
  refine ⟨interior U, isOpen_interior,
    singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hu), ?_⟩
  filter_upwards [hc, he] with q h g
  exact (encard_mono ((inter_subset_inter Subset.rfl interior_subset).trans h)).trans g

/-- The local analytic inputs are the ordinary uniqueness boxes and the
implicit-function data at a singular zero. The conclusion is an upper
bound on an open neighborhood in the full product of sites and masses. -/
theorem neighborhood (ha : StrictMono a) (hm : ∀ i, 0 < m i) (hn : 2 ≤ n)
    (simple : ∀ z ∈ physical (lineParams a m),
      (∀ b, Special a m b 0 → z ≠ (b : ℂ)) → LocalBound (lineParams a m) {z} 1)
    (implicitData : ∀ b, Special a m b 0 → Nonempty (Chart a m b)) :
    ∀ᶠ p in 𝓝 (lineParams a m), (physical p).encard ≤ n + 3 := by
  let S := physical (lineParams a m)
  have hc : Function.Injective (lineParams a m).1 :=
    Complex.ofReal_injective.comp ha.injective
  have he := line_count ha hm hn
  rw [← plane_count] at he
  have hle : S.encard ≤ n + 3 := by
    rcases he with h|h
    · exact h.le.trans (by gcongr; norm_num)
    · exact h.1.le
  have hf : S.Finite := finite_of_encard_le_coe (k := n+3) (by push_cast; exact hle)
  by_cases hex : ∃ b, Special a m b 0
  · obtain ⟨b, hb⟩ := hex
    have hS : S.encard = n + 1 := he.resolve_right (fun h => h.2 b hb)
    have hmem : (b:ℂ) ∈ S := (real_plane _).mpr (by simpa using hb.toRoot)
    have hrest : (S \ {(b:ℂ)}).encard = n := by
      have h := (encard_sdiff_singleton_add_one hmem).trans hS
      exact le_antisymm ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h.le)
        ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h.ge)
    have hs := simple_union (p := lineParams a m) (hf.sdiff (t := {(b:ℂ)})) (by
      rintro z ⟨hz, hne⟩
      apply simple z hz
      intro t ht
      rw [(special_unique ha hm hn ht hb).1]
      exact hne)
    obtain ⟨C⟩ := implicitData b hb
    have hu := hs.union (chart_bound ha hm hn hb C)
    rw [sdiff_union_of_subset (singleton_subset_iff.mpr hmem), hrest] at hu
    exact hu.global hc hm
  · have hv := simple_union hf (fun z hz => simple z hz (fun b hb => False.elim (hex ⟨b,hb⟩)))
    filter_upwards [hv.global hc hm] with q hq
    exact hq.trans hle

#print axioms real_plane
#print axioms neighborhood
end Sharp
