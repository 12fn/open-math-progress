import J113
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

open Harmonic

theorem apart {i : ℕ} (h : i < j) (hx : x ∈ zone i) (hy : x ∈ zone j) : False := by
  have ha : Harmonic.step i * 4 ≤ Harmonic.step j := by
    unfold Harmonic.step
    rw [show 4 = 2^2 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ : x ≤ 3 * Harmonic.step i := (mem_Ioc.mp (mem_filter.mp hx).1).2
  have h₂ : Harmonic.step j < x := (mem_Ioc.mp (mem_filter.mp hy).1).1
  omega

theorem sum_zones {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : Summable f) :
    Summable (fun i => ∑ x ∈ zone i, f x) := by
  let p : (Σ i, ↥(zone i)) → ℕ := fun z => z.2.val
  have hi : Function.Injective p := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    change x.val=y.val at he
    have : i=j := by
      rcases lt_trichotomy i j with h|h|h
      · exact (apart h x.property (he.symm ▸ y.property)).elim
      · exact h
      · exact (apart h y.property (he ▸ x.property)).elim
    subst j
    congr 1
    exact Subtype.ext he
  have hh := ((summable_sigma_of_nonneg (f := f ∘ p) (fun _ => hf _)).mp
    (hs.comp_injective hi)).2
  simp only [Function.comp_apply,p,tsum_fintype] at hh
  simpa only [← Finset.attach_eq_univ,Finset.sum_attach] using hh


end
end A239428.Thin
