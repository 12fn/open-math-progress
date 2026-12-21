import Mathlib.Tactic.LinearCombination
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Dimension from separating pairs. For a fixed frame of n disjoint swaps,
each two-element subset p has a pair of matchings (x p, y p). Swaps in
p exchange these matchings and all others fix both. -/
noncomputable section
namespace GenomeLaw
open Finset
set_option autoImplicit false

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
abbrev SetsOf (ι : Type) [Fintype ι] (d : ℕ) :=
  ↥((univ : Finset ι).powersetCard d)

-- The common linear algebra for single switches (d = 2)
-- and mixed differences from two switches (d = 4).
theorem dimension_by_signs {d : ℕ} {W : Type} [AddCommGroup W]
    [Module ℝ W] [Module.Finite ℝ W] (T : ι → W → W)
    (Δ : SetsOf ι d → W →ₗ[ℝ] ℝ)
    (neg : ∀ p, ∀ i ∈ p.val, ∀ f, Δ p (T i f) = -Δ p f)
    (pos : ∀ p, ∀ i ∉ p.val, ∀ f, Δ p (T i f) = Δ p f)
    (sep : ∀ p, ∃ f, Δ p f ≠ 0) :
    (Fintype.card ι).choose d ≤ Module.finrank ℝ W := by
  classical
  have build (p : SetsOf ι d) (s : Finset ι) (hs : s ⊆ p.val) :
      ∃ f, Δ p f ≠ 0 ∧ ∀ r, ¬ s ⊆ r.val → Δ r f = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨f,hf⟩ := sep p
      exact ⟨f,hf,fun r h => (h (empty_subset _)).elim⟩
    | @insert i s _ ih =>
      obtain ⟨hi,hs'⟩ := insert_subset_iff.mp hs
      obtain ⟨f,hd,he⟩ := ih hs'
      refine ⟨f - T i f, ?_, ?_⟩
      · rw [map_sub, neg p i hi]
        exact fun h => hd (by linarith)
      · intro r hr
        rw [map_sub]
        by_cases h : i ∈ r.val
        · have z := he r fun H => hr (insert_subset_iff.mpr ⟨h,H⟩)
          rw [neg r i h, z, neg_zero, sub_self]
        · rw [pos r i h, sub_self]
  have isolate (p : SetsOf ι d) :
      ∃ f, Δ p f ≠ 0 ∧ ∀ r, p ≠ r → Δ r f = 0 := by
    obtain ⟨f,hd,he⟩ := build p p.val (Subset.refl _)
    refine ⟨f, hd, fun r h => he r fun H => h ?_⟩
    exact Subtype.ext (eq_of_subset_of_card_le H
      (by rw [(mem_powersetCard.mp p.property).2, (mem_powersetCard.mp r.property).2]))
  choose v hv using isolate
  have lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c h p
    have a := congrArg (Δ p) h
    simp only [map_sum, map_zero, map_smul, smul_eq_mul] at a
    rw [Finset.sum_eq_single p] at a
    · exact (mul_eq_zero.mp a).resolve_right (hv p).1
    · intro r _ hr
      rw [(hv r).2 p hr, mul_zero]
    · simp
  have h := lin.fintype_card_le_finrank
  simpa [SetsOf, Fintype.card_coe, card_powersetCard] using h

theorem dimension (W : Submodule ℝ (Ω → ℝ))
    (τ : ι → Ω → Ω) (x y : SetsOf ι 2 → Ω)
    (stable : ∀ i, ∀ f ∈ W, (fun a => f (τ i a)) ∈ W)
    (swap : ∀ p : SetsOf ι 2, ∀ i ∈ p.val, τ i (x p) = y p ∧ τ i (y p) = x p)
    (fix : ∀ p : SetsOf ι 2, ∀ i ∉ p.val, τ i (x p) = x p ∧ τ i (y p) = y p)
    (sep : ∀ p, ∃ f ∈ W, f (x p) ≠ f (y p)) :
    (Fintype.card ι).choose 2 ≤ Module.finrank ℝ W := by
  let T (i : ι) (f : W) : W := ⟨_, stable i _ f.property⟩
  let ev (a : Ω) : (Ω → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a
  let Δ (p : SetsOf ι 2) : W →ₗ[ℝ] ℝ :=
    (ev (x p) - ev (y p)).comp W.subtype
  apply dimension_by_signs T Δ
  · intro p i hi f
    change f.val (τ i (x p)) - f.val (τ i (y p)) = -(f.val (x p) - f.val (y p))
    rw [(swap p i hi).1, (swap p i hi).2, neg_sub]
  · intro p i hi f
    change f.val (τ i (x p)) - f.val (τ i (y p)) = f.val (x p) - f.val (y p)
    rw [(fix p i hi).1, (fix p i hi).2]
  · intro p
    obtain ⟨f,hf,hd⟩ := sep p
    exact ⟨⟨f,hf⟩, sub_ne_zero.mpr hd⟩

#print axioms dimension_by_signs
#print axioms dimension
end GenomeLaw
end
